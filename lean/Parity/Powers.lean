import Parity.Compression

/-! Exact equivalence without a prefactor. We take powers only of the
given finite set of triples. No strategy of the game is assumed to factor. -/
open Finset RepeatedGHZ
open scoped Classical
noncomputable section
namespace GHZ
variable {I Ω : Type} [Fintype I] [Fintype Ω] {P K : ℕ} {a b c : Ω → Words I}

def rep (n : ℕ) (a : Ω → Words I) (w : Fin n → Ω) : Words (Fin n × I) :=
  fun ij => a (w ij.1) ij.2

omit [Fintype I] in
lemma slices {n : ℕ} {R : ℕ} (S : Finset (Words (Fin n × I))) (T : Fin n → Finset (Words I))
    (hc : ∀ j, (T j).card ≤ R) (ht : ∀ x ∈ S, ∀ j, (fun i => x (j,i)) ∈ T j) :
    S.card ≤ R^n := by
  have hi : S.card ≤ (Fintype.piFinset T).card := by
    refine card_le_card_of_injOn (fun x j i => x (j,i))
      (fun x hx => Fintype.mem_piFinset.mpr (ht x hx)) ?_
    intro x _ y _ h
    exact funext fun ⟨j,i⟩ => congrFun (congrFun h j) i
  rw [Fintype.card_piFinset] at hi
  have he := Finset.prod_le_prod' (s:=univ) (fun j _ => hc j)
  simpa using hi.trans he

lemma Caps.rep (ca : Caps a P K) (n : ℕ) : Caps (GHZ.rep n a) (P^n) (K^n) := by
  constructor
  · apply slices _ (fun _ => low a) (fun _ => ca.par)
    intro x hx j
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨a (w j),mem_image_of_mem _ (mem_univ _),rfl⟩
  · intro u
    apply slices _ (fun j => fibre a (fun i => u (j,i))) (fun _ => ca.same _)
    intro x hx j
    obtain ⟨hy,he⟩ := mem_filter.mp hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_image.mpr ⟨w j,mem_univ _,rfl⟩,funext fun i => congrFun he (j,i)⟩

lemma Cloud.rep (C : Cloud a b c P K) (n : ℕ) :
    Cloud (GHZ.rep n a) (GHZ.rep n b) (GHZ.rep n c) (P^n) (K^n) where
  zero w := funext fun ⟨j,i⟩ => congrFun (C.zero (w j)) i
  unique w z e f := funext fun j => C.unique (w j) (z j)
    (funext fun i => congrFun e (j,i)) (funext fun i => congrFun f (j,i))
  capA := C.capA.rep n
  capB := C.capB.rep n
  capC := C.capC.rep n

lemma remove_constant {A B D : ℕ} (hb : 0 < B) (h : ∀ n : ℕ, A^n ≤ D*B^n) : A ≤ B := by
  by_contra! hn
  have ht : 1 < (A:ℝ)/B := by
    rw [one_lt_div (by positivity : 0 < (B : ℝ))]
    exact_mod_cast hn
  obtain ⟨n,hh⟩ := pow_unbounded_of_one_lt (D:ℝ) ht
  rw [div_pow,lt_div_iff₀ (by positivity)] at hh
  exact (not_lt.mpr (show (A:ℝ)^n ≤ D*(B:ℝ)^n by exact_mod_cast h n)) hh

/-- Pointwise upper bound including arbitrary cross-coordinate responses. -/
def GameBound (d R : ℕ) := ∀ n, ∀ f g h : Bits n → Bits n,
  (winning f g h).card ^ d ≤ R^n

/-- The alphabet size is unrestricted. There may be many lifts of each parity. -/
def PackingBound (d R : ℕ) := ∀ (I Ω : Type) [Fintype I] [Fintype Ω]
    (a b c : Ω → Words I) (k l : ℕ),
    Cloud a b c (2^(k+l)) (2^k) → Fintype.card Ω ^ d ≤ (16^k)^d * R^l

theorem packing_of_game {d R : ℕ} (hr : 0 < R) (H : GameBound d R) :
    PackingBound d R := by
  intro I Ω _ _ a b c k l C
  apply remove_constant (D := (2*16^4)^d) (by positivity)
  intro n
  have hk : 12*(2^k)^n ≤ 2^(4+k*n) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ (by decide)
  have hp : 12*(2^(k+l))^n ≤ 2^(4+k*n+l*n) := by
    rw [add_assoc,← add_mul,pow_add 2 4,pow_mul]
    exact Nat.mul_le_mul_right _ (by decide)
  obtain ⟨f,g,h,hm⟩ := compress (C.rep n) hk hp
  rw [Fintype.card_fun,Fintype.card_fin,pow_add,pow_mul] at hm
  have hs := Nat.pow_le_pow_left hm d
  rw [mul_pow] at hs
  have hh := hs.trans (Nat.mul_le_mul_left _ (H _ f g h))
  rw [pow_mul R l n] at hh
  rw [←pow_mul,Nat.mul_comm n d,pow_mul] at hh
  rw [← mul_assoc, mul_pow _ _ d, mul_pow _ _ d, ← pow_mul (16^k) n d,
    Nat.mul_comm n d, pow_mul] at hh
  rw [mul_pow]
  exact hh.trans_eq (by ring)

end GHZ
