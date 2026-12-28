import Parity.Endpoint

/-! Adapted from the typical-set argument in Eric Li's
sum-difference-exponents-lean (Apache-2.0) to arbitrary observations. -/
open Finset Real
open scoped Classical
noncomputable section
namespace GHZ
structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ i, 0 < w i
  total : ∑ i, w i = 1

namespace Law
variable {Ω Λ X Y Z : Type} [Fintype Ω] [Fintype Λ]
variable (p : Law Ω) (q : Law Λ)

def mass (f : Ω → X) (x : X) := ∑ i, if f i = x then p.w i else 0
def info (f : Ω → X) (i : Ω) := -log (p.mass f (f i))
def H (f : Ω → X) := ∑ i, p.w i * p.info f i
def V (f : Ω → X) := ∑ i, p.w i * (p.info f i - p.H f)^2
def A (f : Ω → X) [Add X] := p.H f - p.H (twice ∘ f)

lemma mass_pos (f : Ω → X) (i : Ω) : 0 < p.mass f (f i) := by
  unfold mass
  apply sum_pos'
  · intro j _
    split
    · exact (p.pos _).le
    · exact le_rfl
  · exact ⟨i,mem_univ _,by simpa using p.pos i⟩

lemma mass_le (f : Ω → X) (S : Finset X) : ∑ y ∈ S, p.mass f y ≤ 1 := by
  unfold mass
  rw [sum_comm,← p.total]
  apply sum_le_sum
  intro i _
  simp only [sum_ite_eq]
  split
  · exact le_rfl
  · exact (p.pos _).le

lemma H_nonneg (f : Ω → X) : 0 ≤ p.H f := by
  apply sum_nonneg
  intro i _
  have hl : p.mass f (f i) ≤ 1 := by simpa using p.mass_le f {f i}
  exact mul_nonneg (p.pos i).le (neg_nonneg.mpr (log_nonpos (p.mass_pos _ _).le hl))

lemma A_nonneg [Add X] (f : Ω → X) : 0 ≤ p.A f := by
  apply sub_nonneg.mpr
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (p.pos i).le
  apply neg_le_neg
  apply log_le_log (p.mass_pos f i)
  apply sum_le_sum
  intro j _
  by_cases e : f j = f i
  · simp [e]
  · rw [if_neg e]
    exact ite_nonneg (p.pos _).le le_rfl

lemma independent_sum (u : Ω → ℝ) (v : Λ → ℝ) :
    ∑ i : Ω × Λ, u i.1 * v i.2 = (∑ i, u i)*(∑ j, v j) := by
  rw [Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]

def tensor : Law (Ω × Λ) where
  w i := p.w i.1 * q.w i.2
  pos i := mul_pos (p.pos _) (q.pos _)
  total := by rw [independent_sum,p.total,q.total,one_mul]

lemma centered (f : Ω → X) : ∑ i, p.w i * (p.info f i - p.H f) = 0 := by
  simp only [mul_sub,sum_sub_distrib,←sum_mul,p.total,one_mul,H,sub_self]

lemma product (f : Ω → X) (g : Λ → Y) (h : Ω × Λ → Z)
    (eq : ∀ i j, h i = h j ↔ f i.1 = f j.1 ∧ g i.2 = g j.2) :
    (p.tensor q).H h = p.H f + q.H g ∧ (p.tensor q).V h = p.V f + q.V g := by
  have hin (i : Ω × Λ) : (p.tensor q).info h i = p.info f i.1 + q.info g i.2 := by
    have hm : (p.tensor q).mass h (h i) =
        p.mass f (f i.1) * q.mass g (g i.2) := by
      unfold mass
      rw [Fintype.sum_prod_type, sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      simp only [eq]
      by_cases hx : f x = f i.1 <;> by_cases hy : g y = g i.2 <;>
        simp [hx,hy,tensor]
    unfold info
    rw [hm,log_mul (p.mass_pos f _).ne' (q.mass_pos g _).ne',neg_add]
  have hh : (p.tensor q).H h = p.H f + q.H g := by
    trans ∑ i : Ω × Λ, ((p.w i.1 * p.info f i.1) * q.w i.2 + p.w i.1 * (q.w i.2 * q.info g i.2))
    · apply sum_congr rfl
      intro i _
      rw [hin]
      dsimp only [tensor]
      ring
    · rw [sum_add_distrib,independent_sum (fun i => p.w i * p.info f i) q.w,
        independent_sum p.w (fun i => q.w i * q.info g i),p.total,q.total,one_mul,mul_one]
      rfl
  refine ⟨hh,?_⟩
  unfold V
  rw [hh]
  let a (i : Ω) := p.info f i - p.H f
  let b (i : Λ) := q.info g i - q.H g
  trans ∑ i : Ω × Λ, ((p.w i.1 * (a i.1)^2) * q.w i.2 +
      p.w i.1 * (q.w i.2 * (b i.2)^2) + 2*((p.w i.1*a i.1)*(q.w i.2*b i.2)))
  · apply sum_congr rfl
    intro i _
    rw [hin]
    dsimp only [a,b,tensor]
    ring
  · rw [sum_add_distrib,sum_add_distrib,← mul_sum,
        independent_sum (fun i => p.w i * a i^2) q.w,independent_sum p.w (fun i => q.w i * b i^2),
        independent_sum (fun i => p.w i * a i) (fun i => q.w i * b i),p.total,q.total]
    dsimp only [a,b]
    rw [centered,zero_mul,mul_zero,one_mul,mul_one,add_zero]

end Law
end GHZ
