import Parity.Extract

/-! Two linear maps and simultaneous selection of all three colors. -/
open Finset RepeatedGHZ
open scoped Classical
noncomputable section
namespace GHZ
variable {I Ω : Type} [Fintype I] [Fintype Ω] {k l P K : ℕ}

structure Cloud (a b c : Ω → Words I) (P K : ℕ) : Prop where
  zero : ∀ i, a i + b i + c i = 0
  unique : ∀ i j, a j = a i → b j = b i → j = i
  capA : Caps a P K
  capB : Caps b P K
  capC : Caps c P K

/-- A finite set of distinct zero-sum triples with at most P parity vectors per
color and K letters per parity is packed into l rounds after losing at most
a factor 2 * 16^k. There is no restriction on how the letters were obtained. -/
theorem compress {a b c : Ω → Words I} (C : Cloud a b c P K)
    (hk : 12*K ≤ 2^k) (hp : 12*P ≤ 2^(k+l)) :
    ∃ f g h : Bits l → Bits l, Fintype.card Ω ≤ 2*16^k*(winning f g h).card := by
  let B (i : Ω) := bad k l a i ∪ bad k l b i ∪ bad k l c i
  have hB (i : Ω) : 2*(B i).card ≤ Fintype.card (Seed I k l) := by
    unfold B
    linarith only [bad_small C.capA hk hp i,bad_small C.capB hk hp i,
      bad_small C.capC hk hp i,card_union_le (bad k l a i) (bad k l b i),
      card_union_le (bad k l a i ∪ bad k l b i) (bad k l c i)]
  obtain ⟨r,hr⟩ := many B hB
  let S := {i ∈ (univ : Finset Ω) | r ∉ B i}
  let tag (i : Ω) := (r.1 (a i),r.1 (b i))
  obtain ⟨x,hx⟩ := bucket S tag
  let T := {i ∈ S | tag i = x}
  have good (i : Ω) (hi : i ∈ T) : (r ∉ bad k l a i ∧ r ∉ bad k l b i) ∧ r ∉ bad k l c i := by
    have he : r ∉ B i := (mem_filter.mp (mem_filter.mp hi).1).2
    simpa only [B,mem_union,not_or] using he
  have fixed (i : Ω) (hi : i ∈ T) (j : Ω) (hj : j ∈ T) :
      r.1 (a j) = r.1 (a i) ∧ r.1 (b j) = r.1 (b i) ∧ r.1 (c j) = r.1 (c i) := by
    have he : tag j = tag i := (mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    refine ⟨h₁,h₂,?_⟩
    have hz := congrArg (⇑r.1) ((C.zero j).trans (C.zero i).symm)
    simp only [map_add,h₁,h₂,add_right_inj] at hz
    exact hz
  have sepA : Separates T (fun i => r.2 (a i)) :=
    fun i hi j hj e => congrArg r.2 (decode (good i hi).1.1 (fixed i hi j hj).1 e)
  have sepB : Separates T (fun i => r.2 (b i)) :=
    fun i hi j hj e => congrArg r.2 (decode (good i hi).1.2 (fixed i hi j hj).2.1 e)
  have sepC : Separates T (fun i => r.2 (c i)) :=
    fun i hi j hj e => congrArg r.2 (decode (good i hi).2 (fixed i hi j hj).2.2 e)
  obtain ⟨f,g,h,hh⟩ := extract (fun i => by rw [← map_add,← map_add,C.zero,map_zero])
    sepA sepB sepC (fun i hi j hj e₁ e₂ => C.unique i j
      (decode (good i hi).1.1 (fixed i hi j hj).1 (congrArg twice e₁))
      (decode (good i hi).1.2 (fixed i hi j hj).2.1 (congrArg twice e₂)))
  refine ⟨f,g,h,hr.trans ?_⟩
  have hc : Fintype.card (Lift k × Lift k) = 16^k := by
    simp only [Fintype.card_prod,Lift,Fintype.card_fun,ZMod.card,Fintype.card_fin,← mul_pow]
    rfl
  rw [hc] at hx
  rw [mul_assoc]
  exact Nat.mul_le_mul_left 2 (hx.trans (Nat.mul_le_mul_left _ hh))

end GHZ
