import Parity.Converse

/-! Two parity sections versus three. The first test is stated for a
chosen witness per attained difference. The third letter is minus the sum. -/
open RepeatedGHZ Finset Real Projections.ExactShin
open scoped Classical
noncomputable section
namespace GHZ

variable {Ω I : Type} [Fintype Ω] [Fintype I]

def separated (a : Ω → Words I) := ∀ i j, twice (a i) = twice (a j) → a i = a j

def rowLog (a : Ω → Words I) := log (letters a).card

structure Triple (a b c : Ω → Words I) : Prop where
  zero : ∀ i, a i + b i + c i = 0
  inj : Function.Injective (fun i => a i - b i)

def TwoSections := ∀ (I Ω : Type) [Fintype I] [Fintype Ω] [Nonempty Ω]
    (a b c : Ω → Words I), Triple a b c → separated a → separated b →
    3 * log (Fintype.card Ω) ≤ 2*(rowLog a + rowLog b) + (3*target-4)*rowLog c

def ThreeSections (θ : ℝ) := ∀ (I Ω : Type) [Fintype I] [Fintype Ω] [Nonempty Ω]
    (a b c : Ω → Words I), Triple a b c → separated a → separated b → separated c →
    3 * log (Fintype.card Ω) ≤ θ * (rowLog a + rowLog b + rowLog c)

variable {a b c : Ω → Words I}

omit [Fintype Ω] [Fintype I] in
lemma inj_of_sections (hz : ∀ i, a i + b i + c i = 0)
    (hu : ∀ i j, a i = a j → b i = b j → i = j)
    (ha : separated a) (hc : separated c) : Triple a b c := by
  refine ⟨hz,?_⟩
  intro i j e
  change a i - b i = a j - b j at e
  have odd (u : Words I) : twice (twice u) = 0 := by
    have h : ∀ x : ZMod 4, (x+x)+(x+x)=0 := by decide
    exact funext fun t => h (u t)
  have key (k : Ω) : a k - b k - c k = twice (a k) := by
    unfold twice
    rw [sub_sub,sub_eq_iff_eq_add,add_assoc, ←add_assoc (a k) (b k) (c k), hz k, add_zero]
  have he : twice (c i) = twice (c j) := by
    have h (k : Ω) : twice (a k - b k) = twice (c k) := by
      have hh := congrArg twice (key k)
      rw [odd] at hh
      unfold twice at hh ⊢
      rw [← sub_eq_zero]
      exact (by abel : (a k-b k+(a k-b k))-(c k+c k) =
        a k-b k-c k+(a k-b k-c k)).trans hh
    rw [←h,←h,e]
  have hc' := hc _ _ he
  have hae : a i = a j := ha i j (by rw [←key,←key,e,hc'])
  apply hu i j hae
  rwa [hae,sub_right_inj] at e

omit [Fintype Ω] [Fintype I] in
lemma Triple.rotate (h : Triple a b c) (ha : separated a) (hb : separated b) :
    Triple b c a := by
  apply inj_of_sections _ _ hb ha
  · intro i
    rw [add_comm,←add_assoc,h.zero]
  · intro i j eb ec
    have e := (h.zero i).trans (h.zero j).symm
    rw [eb,ec,add_left_inj,add_left_inj] at e
    exact h.inj (by simp only [e,eb])

theorem three_of_two (H : TwoSections) : ThreeSections target := by
  intro I Ω _ _ _ a b c h ha hb hc
  have h' := h.rotate ha hb
  have h'' := h'.rotate hb hc
  linarith only [H I Ω a b c h ha hb,H I Ω b c a h' hb hc,H I Ω c a b h'' hc ha]

lemma separated_ent (L : Law Ω) (ha : separated a) :
    L.H (twice ∘ a) ≤ rowLog a ∧ L.A a = 0 := by
  have he : L.H a = L.H (twice ∘ a) := by
    rw [L.entropy,L.entropy]
    apply ent_eq_of_equiv
    intro i _ j _
    exact ⟨fun h => congrArg twice h,ha i j⟩
  rw [Law.A,← he,sub_self]
  exact ⟨(L.entropy _).trans_le (ent_bound L.asProb a (letters a) _ (fun i _ => mem_image_of_mem _ (mem_univ i)) le_rfl),rfl⟩

variable {θ : ℝ}

theorem sections_of_rate (h0 : 0 ≤ θ) (h2 : θ ≤ 2) (H : Rate θ) :
    ThreeSections θ := by
  intro I Ω _ _ _ a b c h ha hb hc
  let T : Sample := {
    Ω := Ω, I := I, fin := inferInstance, dim := inferInstance
    law := Law.flat Ω
    row := fun j => if j = 0 then a else if j = 1 then b else c
    zero := h.zero
    unique := fun i j ea eb => h.inj (by
      change a j = a i at ea
      change b j = b i at eb
      simp only [ea,eb]) }
  have h₀ : T.P 0 ≤ rowLog a ∧ T.A 0 = 0 := separated_ent (Law.flat Ω) ha
  have h₁ : T.P 1 ≤ rowLog b ∧ T.A 1 = 0 := separated_ent (Law.flat Ω) hb
  have h₂ : T.P 2 ≤ rowLog c ∧ T.A 2 = 0 := separated_ent (Law.flat Ω) hc
  have hj : T.J = log (Fintype.card Ω) := Law.flat_H
  have hh := info_of_rate h0 h2 H T
  rw [hj,h₀.2,h₁.2,h₂.2,add_zero,add_zero,mul_zero,add_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀.1 h₁.1) h₂.1) h0)

lemma enc_sep_log {n : ℕ} [Nonempty Ω] (f : Bits n → Bits n) (x : Ω → Bits n) :
    separated (enc f ∘ x) ∧ rowLog (enc f ∘ x) ≤ n*log 2 := by
  constructor
  · intro i j e
    have h := question_eq.mpr e
    simp only [Function.comp_apply,question_enc] at h
    exact congrArg (enc f) h
  · have hs : letters (enc f ∘ x) ⊆ univ.image (enc f) := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact mem_image_of_mem _ (mem_univ (x i))
    have hc : (letters (enc f ∘ x)).card ≤ 2^n :=
      (card_le_card hs).trans (card_image_le.trans (by simp [Bits]))
    obtain ⟨i⟩ := ‹Nonempty Ω›
    have hp : 0 < (letters (enc f ∘ x)).card :=
      card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ i)⟩
    have hl := log_le_log (by exact_mod_cast hp : 0 < ((letters (enc f ∘ x)).card:ℝ))
      (Nat.cast_le (α:=ℝ) |>.mpr hc)
    simpa only [rowLog,Nat.cast_pow,Nat.cast_ofNat,log_pow] using hl

theorem rate_of_sections (h0 : 0 ≤ θ) (H : ThreeSections θ) : Rate θ := by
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
  obtain ⟨ha,ca⟩ := enc_sep_log f x
  obtain ⟨hb,cb⟩ := enc_sep_log g y
  obtain ⟨hc,cc⟩ := enc_sep_log h z
  have hop : Triple (enc f ∘ x) (enc g ∘ y) (enc h ∘ z) := by
    refine inj_of_sections ?_ ?_ ha hc
    · intro i
      have hw : wins f g h i.val := (mem_filter.mp i.property).2
      exact funext fun j => code_zero _ _ _ _ _ (hw j)
    · intro i j ea eb
      have ex := congrArg question ea
      have ey := congrArg question eb
      simp only [Function.comp_apply,question_enc] at ex ey
      exact Subtype.ext (Prod.ext ex ey)
  have hh := H (Fin n) Ω _ _ _ hop ha hb hc
  change 3*log (Fintype.card ↥(winning f g h)) ≤ _ at hh
  rw [Fintype.card_coe] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (add_le_add (add_le_add ca cb) cc) h0]

theorem section_test :
    (∀ n, ∀ f g h : Bits n → Bits n, (winning f g h).card ^ 2 ≤ 12^n) ↔
      ThreeSections target := by
  have h : Rate target ↔ ThreeSections target :=
    ⟨sections_of_rate target_range.1 target_range.2,rate_of_sections target_range.1⟩
  rw [←h]
  unfold Rate
  simp only [target_count]

theorem game_of_two (H : TwoSections) :
    ∀ n, ∀ f g h : Bits n → Bits n, (winning f g h).card ^ 2 ≤ 12^n :=
  section_test.mpr (three_of_two H)

end GHZ
