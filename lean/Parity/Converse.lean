import Parity.Information

/-! A converse on the uniform law of winning pairs and the exact exponent. -/
open Finset Real RepeatedGHZ Projections.ExactShin
open scoped Classical
noncomputable section
namespace GHZ

variable {n : ℕ} {Ω : Type} [Fintype Ω] {θ : ℝ}

def Law.flat (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  w _ := (Fintype.card Ω : ℝ)⁻¹
  pos _ := by have := Fintype.card_pos (α:=Ω); positivity
  total := by
    have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [h]

lemma Law.flat_H [Nonempty Ω] : (Law.flat Ω).H id = log (Fintype.card Ω) := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Law.H,Law.info,Law.mass,Law.flat,log_inv,h]

lemma Law.local_row (p : Law Ω) (f : Bits n → Bits n) (x : Ω → Bits n) :
    p.H (twice ∘ (enc f ∘ x)) ≤ n * log 2 ∧ p.A (enc f ∘ x) = 0 := by
  refine ⟨?_,?_⟩
  · rw [p.entropy]
    have h := ent_bound p.asProb (twice ∘ (enc f ∘ x)) (low (enc f ∘ x)) (2^n)
      (fun i _ => mem_image.mpr ⟨_,mem_image_of_mem _ (mem_univ i),rfl⟩) (enc_caps f x).par
    simpa only [Nat.cast_pow,Nat.cast_ofNat,log_pow] using h
  · unfold Law.A
    rw [sub_eq_zero,p.entropy,p.entropy]
    apply ent_eq_of_equiv
    intro i _ j _
    refine ⟨fun h => congrArg twice h,fun h => ?_⟩
    have e := question_eq.mpr h
    simp only [Function.comp_apply,question_enc] at e
    exact congrArg (enc f) e

theorem rate_of_info (h0 : 0 ≤ θ) (H : Information θ) : Rate θ := by
  intro n f g h
  rcases (winning f g h).eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero,log_zero]
    have hl : 0 < log 2 := log_pos (by norm_num)
    positivity
  let Ω := ↥(winning f g h)
  have : Nonempty Ω := he.to_subtype
  let x (i : Ω) := i.val.1
  let y (i : Ω) := i.val.2
  let z (i : Ω) := third (x i) (y i)
  let a := enc f ∘ x
  let b := enc g ∘ y
  let c := enc h ∘ z
  let T : Sample := {
    Ω := Ω, I := Fin n, fin := inferInstance, dim := inferInstance
    law := Law.flat Ω
    row := fun j => if j = 0 then a else if j = 1 then b else c
    zero := by
      intro i
      have hw : wins f g h i.val := (mem_filter.mp i.property).2
      exact funext fun j => code_zero _ _ _ _ _ (hw j)
    unique := by
      intro i j ha hb
      have ex := congrArg question (show a j = a i from ha)
      have ey := congrArg question (show b j = b i from hb)
      simp only [a,b,Function.comp_apply,question_enc] at ex ey
      exact Subtype.ext (Prod.ext ex ey) }
  have h₀ : T.P 0 ≤ n*log 2 ∧ T.A 0 = 0 := (Law.flat Ω).local_row f x
  have h₁ : T.P 1 ≤ n*log 2 ∧ T.A 1 = 0 := (Law.flat Ω).local_row g y
  have h₂ : T.P 2 ≤ n*log 2 ∧ T.A 2 = 0 := (Law.flat Ω).local_row h z
  have hj : T.J = log (winning f g h).card := by
    change (Law.flat Ω).H id = _
    rw [Law.flat_H,Fintype.card_coe]
  have hh := H T
  rw [hj,h₀.2,h₁.2,h₂.2] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀.1 h₁.1) h₂.1) h0]

theorem entropy_equivalence (h0 : 0 ≤ θ) (h2 : θ ≤ 2) : Rate θ ↔ Information θ :=
  ⟨info_of_rate h0 h2,rate_of_info h0⟩

def target := log 12 / (2 * log 2)

lemma target_log : target * log 2 = log 12 / 2 := by
  have h : 0 < log 2 := log_pos (by norm_num)
  unfold target
  field_simp

lemma target_range : 0 ≤ target ∧ target ≤ 2 := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have hl : 0 < log 12 := log_pos (by norm_num)
  have hu := log_le_log (by norm_num : (0:ℝ) < 12) (by norm_num : (12:ℝ) ≤ 2^4)
  rw [log_pow] at hu
  norm_num only [Nat.cast_ofNat] at hu
  unfold target
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

lemma target_count (m n : ℕ) :
    m^2 ≤ 12^n ↔ log m ≤ target * (n * log 2) := by
  by_cases hm : m = 0
  · have h : 0 < log 2 := log_pos (by norm_num)
    simp only [hm,Nat.cast_zero,log_zero,zero_pow (show 2 ≠ 0 by decide),Nat.zero_le,true_iff]
    exact mul_nonneg target_range.1 (by positivity)
  have e : m^2 ≤ 12^n ↔ (m:ℝ)^2 ≤ 12^n := by norm_cast
  rw [e,←log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,
    mul_left_comm target,target_log]
  norm_num only [Nat.cast_ofNat]
  constructor <;> intro hh <;> linarith only [hh]

theorem exact_information :
    (∀ n, ∀ f g h : Bits n → Bits n, (winning f g h).card ^ 2 ≤ 12^n) ↔
    ∀ T : Sample, 3*T.J ≤ target*(T.P 0+T.P 1+T.P 2) +
      (4-target)*(T.A 0+T.A 1+T.A 2) := by
  change _ ↔ Information target
  rw [←entropy_equivalence target_range.1 target_range.2]
  unfold Rate
  simp only [target_count]

end GHZ
