import Parity.Sample

/-! A single typical set for the seven information functions. Adapted from
the typical-set argument in Eric Li's sum-difference-exponents-lean (Apache-2.0). Every bound here refers to the same set of triples. -/
open Finset Real
open scoped Classical
noncomputable section
namespace GHZ
namespace Sample
variable (T : Sample)

def loss (i : T.Ω) := (T.law.info id i - T.J)^2 +
    ∑ j, ((T.law.info (T.row j) i - T.law.H (T.row j))^2 +
    (T.law.info (twice ∘ T.row j) i - T.P j)^2)

lemma expected : ∑ i, T.law.w i * T.loss i = T.V := by
  simp only [loss,V,P,J,Law.V,mul_add,mul_sum,sum_add_distrib]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j =>
      T.law.w i * (T.law.info (T.row j) i - T.law.H (T.row j))^2),
    sum_comm (s:=univ) (t:=univ) (f:=fun i j =>
      T.law.w i * (T.law.info (twice ∘ T.row j) i - T.law.H (twice ∘ T.row j))^2)]

def regular (t : ℝ) := {i ∈ (univ : Finset T.Ω) | T.loss i ≤ t^2}

lemma good {t : ℝ} (_ht : 0 < t) (h : 2*T.V < t^2) :
    1/2 ≤ ∑ i ∈ T.regular t, T.law.w i := by
  have he : t^2*(1-∑ i ∈ T.regular t, T.law.w i) ≤ T.V := by
    rw [← T.expected,← T.law.total,← sum_sdiff (subset_univ (T.regular t)),add_sub_cancel_right,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (subset_univ (univ \ T.regular t)) (f := fun i => T.law.w i * T.loss i) ?_)
    · apply sum_le_sum
      intro i hi
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (T.law.pos i).le
      exact le_of_not_ge fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
    · intro i _ _
      unfold loss
      apply mul_nonneg (T.law.pos _).le
      exact add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  nlinarith

lemma bounds {t : ℝ} (ht : 0 < t) {i : T.Ω} (hi : i ∈ T.regular t) (j : Fin 3) :
    T.J-t ≤ T.law.info id i ∧
    T.law.info (twice ∘ T.row j) i ≤ T.P j + t ∧
    T.law.info (T.row j) i - T.law.info (twice ∘ T.row j) i ≤ T.A j + 2*t := by
  have hb := (mem_filter.mp hi).2
  unfold loss at hb
  have hm := single_le_sum (s:=univ) (f:=fun j =>
      (T.law.info (T.row j) i - T.law.H (T.row j))^2 +
      (T.law.info (twice ∘ T.row j) i - T.P j)^2)
    (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ j)
  have hc := (add_le_add_right hm ((T.law.info id i - T.J)^2)).trans hb
  have he : T.A j = T.law.H (T.row j) - T.P j := rfl
  rw [he]
  generalize T.law.info id i = x, T.J = y, T.law.info (T.row j) i = z,
      T.law.H (T.row j) = u, T.law.info (twice ∘ T.row j) i = v, T.P j = w at hc ⊢
  have h₁ : y-t ≤ x := by nlinarith [sq_nonneg (z-u),sq_nonneg (v-w)]
  have h₂ : v ≤ w+t := by nlinarith [sq_nonneg (x-y),sq_nonneg (z-u)]
  have h₃ : w-t ≤ v := by nlinarith [sq_nonneg (x-y),sq_nonneg (z-u)]
  have h₄ : z ≤ u+t := by nlinarith [sq_nonneg (x-y),sq_nonneg (v-w)]
  exact ⟨h₁,h₂,by linarith⟩

lemma size {t : ℝ} (ht : 0 < t) (h : 2*T.V < t^2) :
    (T.regular t).Nonempty ∧ T.J-t-log 2 ≤ log (T.regular t).card := by
  have hm := T.good ht h
  have hn : (T.regular t).Nonempty := by
    by_contra! he
    rw [he,sum_empty] at hm
    norm_num at hm
  refine ⟨hn,?_⟩
  have he : 1/2 ≤ ((T.regular t).card:ℝ)*exp (-(T.J-t)) := by
    apply hm.trans
    rw [←nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    have hl := (T.bounds ht hi 0).1
    have hmi : T.law.mass id i = T.law.w i := by simp [Law.mass]
    unfold Law.info at hl
    rw [id_eq,hmi] at hl
    exact (log_le_iff_le_exp (T.law.pos i)).mp (le_neg.mp hl)
  have hlog := log_le_log (by norm_num) he
  rw [log_mul (by exact_mod_cast (card_pos.mpr hn).ne') (exp_pos _).ne',
      log_div (by norm_num) (by norm_num),log_one,log_exp] at hlog
  linarith

def restrict (t : ℝ) (j : Fin 3) (u : ↥(T.regular t)) := T.row j u.val

lemma small_low {t : ℝ} (ht : 0 < t) (j : Fin 3) :
    ((low (T.restrict t j)).card:ℝ) ≤ exp (T.P j + t) := by
  have he : ((low (T.restrict t j)).card:ℝ)*exp (-(T.P j + t)) ≤ 1 := by
    apply le_trans _ (T.law.mass_le (twice ∘ T.row j) (low (T.restrict t j)))
    rw [←nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (le_log_iff_exp_le (T.law.mass_pos (twice ∘ T.row j) i.val)).mp
      (neg_le.mp (T.bounds ht i.property j).2.1)
  rwa [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)] at he

lemma small_fibre {t : ℝ} (ht : 0 < t) (j : Fin 3) (u : Words T.I) :
    ((fibre (T.restrict t j) u).card:ℝ) ≤ exp (T.A j + 2*t) := by
  let F := fibre (T.restrict t j) u
  rcases F.eq_empty_or_nonempty with h|h
  · change (F.card:ℝ) ≤ _
    rw [h,card_empty,Nat.cast_zero]
    exact (exp_pos _).le
  let f := T.row j
  let g := twice ∘ f
  have hsmall : ∑ y ∈ F, T.law.mass f y ≤ T.law.mass g u := by
    unfold Law.mass
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    by_cases hi : f i ∈ F
    · have hg : g i = u := (mem_filter.mp hi).2
      rw [if_pos hg, sum_eq_single_of_mem (f i) hi,if_pos rfl]
      intro y _ hy
      exact if_neg (Ne.symm hy)
    · rw [sum_eq_zero]
      · split <;> first | exact (T.law.pos _).le | exact le_rfl
      intro y hy
      exact if_neg (by intro he; exact hi (he.symm ▸ hy))
  have hu : 0 < T.law.mass g u := by
    obtain ⟨y,hy⟩ := h
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    subst u
    exact T.law.mass_pos g i.val
  have he : (F.card:ℝ)*(T.law.mass g u / exp (T.A j + 2*t)) ≤ T.law.mass g u := by
    apply le_trans _ hsmall
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro y hy
    obtain ⟨hy,hg⟩ := mem_filter.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    subst u
    change T.law.mass g (g i.val) / _ ≤ T.law.mass f (f i.val)
    rw [div_le_iff₀ (exp_pos _), ← log_le_log_iff (T.law.mass_pos g i.val)
      (mul_pos (T.law.mass_pos f i.val) (exp_pos _)),
      log_mul (T.law.mass_pos f i.val).ne' (exp_pos _).ne',log_exp]
    have hb := (T.bounds ht i.property j).2.2
    change -log (T.law.mass f (f i.val)) - -log (T.law.mass g (g i.val)) ≤ _ at hb
    linarith only [hb]
  rw [←mul_div_assoc,div_le_iff₀ (exp_pos _),mul_comm (T.law.mass g u)] at he
  exact le_of_mul_le_mul_right he hu

end Sample
end GHZ
