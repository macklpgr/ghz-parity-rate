import Parity.Hash

/-! From three separated lists to deterministic response tables. -/
open Finset RepeatedGHZ
open scoped Classical
noncomputable section
namespace GHZ
variable {Ω : Type} {n : ℕ}

def bit (x : ZMod 4) : Bool := decide (x+x ≠ 0)
def high (x : ZMod 4) : Bool := decide (x = 2 ∨ x = 3)
def question (x : Lift n) : Bits n := fun j => bit (x j)
def reply (x : Lift n) : Bits n := fun j => high (x j)

lemma bit_code : ∀ u a : Bool, bit (code u a) = u := by decide
lemma code_zero : ∀ x y a b c : Bool,
    (a ^^ b ^^ c) = (x || y) →
    code x a + code y b + code (x ^^ y) c = 0 := by decide
lemma bit_same : ∀ x y : ZMod 4, bit x = bit y ↔ x+x = y+y := by decide
lemma bit_sum : ∀ a b c : ZMod 4, a+b+c = 0 →
    bit c = (bit a ^^ bit b) ∧ (high a ^^ high b ^^ high c) = (bit a || bit b) := by decide

lemma question_eq {x y : Lift n} : question x = question y ↔ twice x = twice y := by
  constructor
  · intro h
    exact funext fun j => (bit_same _ _).mp (congrFun h j)
  · intro h
    exact funext fun j => (bit_same _ _).mpr (congrFun h j)

def Separates (S : Finset Ω) (a : Ω → Lift n) :=
  ∀ i ∈ S, ∀ j ∈ S, twice (a j) = twice (a i) → a j = a i

lemma make_table {S : Finset Ω} {a : Ω → Lift n} (ha : Separates S a) :
    ∃ f : Bits n → Bits n, ∀ i ∈ S, f (question (a i)) = reply (a i) := by
  have ex (x : Bits n) : ∃ y : Bits n, ∀ i ∈ S, question (a i) = x → y = reply (a i) := by
    by_cases h : ∃ i ∈ S, question (a i) = x
    · obtain ⟨i,hi,rfl⟩ := h
      exact ⟨reply (a i),fun j hj e => congrArg reply (ha i hi j hj (question_eq.mp e)).symm⟩
    · exact ⟨fun _ => false,fun i hi e => (h ⟨i,hi,e⟩).elim⟩
  choose f hf using ex
  exact ⟨f,fun i hi => hf _ i hi rfl⟩

theorem extract {S : Finset Ω} {a b c : Ω → Lift n}
    (hz : ∀ i, a i + b i + c i = 0)
    (ha : Separates S a) (hb : Separates S b) (hc : Separates S c)
    (hi : ∀ i ∈ S, ∀ j ∈ S, a j = a i → b j = b i → j = i) :
    ∃ f g h : Bits n → Bits n, S.card ≤ (winning f g h).card := by
  obtain ⟨f,hf⟩ := make_table ha
  obtain ⟨g,hg⟩ := make_table hb
  obtain ⟨h,hh⟩ := make_table hc
  refine ⟨f,g,h,card_le_card_of_injOn (fun i => (question (a i),question (b i))) ?_ ?_⟩
  · intro i hS
    have bitwise (j : Fin n) := bit_sum (a i j) (b i j) (c i j) (congrFun (hz i) j)
    have eq : question (c i) = third (question (a i)) (question (b i)) :=
      funext fun j => (bitwise j).1
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change wins f g h (question (a i),question (b i))
    intro j
    dsimp only
    rw [← eq,hf i hS,hg i hS,hh i hS]
    exact (bitwise j).2
  · intro j hj i hS e
    exact hi i hS j hj (ha i hS j hj (question_eq.mp (congrArg Prod.fst e)))
      (hb i hS j hj (question_eq.mp (congrArg Prod.snd e)))

variable [Fintype Ω]

lemma many {R : Type} [Fintype R] [Nonempty R] [DecidableEq R] (B : Ω → Finset R)
    (hb : ∀ i, 2*(B i).card ≤ Fintype.card R) :
    ∃ r, Fintype.card Ω ≤ 2*#{i | r ∉ B i} := by
  have h (i : Ω) : Fintype.card R ≤ 2*#{r | r ∉ B i} := by
    have h' := card_filter_add_card_filter_not (s:=univ) (fun r : R => r ∈ B i)
    rw [card_univ] at h'
    have he : {r ∈ (univ : Finset R) | r ∈ B i} = B i := by ext; simp
    rw [he] at h'
    have hbi := hb i
    omega
  have hp := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_const,card_univ,smul_eq_mul,←mul_sum] at hp
  obtain ⟨r,_,hr⟩ := exists_le_of_sum_le (f:=fun _ => Fintype.card Ω)
    (g:=fun r => 2*#{i | r ∉ B i}) univ_nonempty (by
      rw [sum_const,card_univ,smul_eq_mul,← mul_sum]
      simp only [card_filter] at hp ⊢
      rwa [sum_comm,mul_comm (Fintype.card R)])
  exact ⟨r,hr⟩

omit [Fintype Ω] in
lemma bucket {R : Type} [Fintype R] [Nonempty R] [DecidableEq R] (S : Finset Ω)
    (t : Ω → R) : ∃ x, S.card ≤ Fintype.card R * #{i ∈ S | t i = x} := by
  have hh := sum_card_fiberwise_eq_card_filter S univ t
  simp only [mem_univ,filter_true] at hh
  obtain ⟨r,_,hr⟩ := exists_le_of_sum_le (f:=fun _ => S.card)
    (g:=fun x => Fintype.card R * #{i ∈ S | t i = x}) univ_nonempty (by
      rw [sum_const,card_univ,smul_eq_mul,← mul_sum,hh])
  exact ⟨r,hr⟩
end GHZ
