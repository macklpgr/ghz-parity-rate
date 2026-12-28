import Parity.Converse

/-! The fixed field geometric step. A line is given by a base point and
three distinct parameters. The direction zero only tests nonemptiness. -/
open Finset Real
open scoped Classical
noncomputable section
namespace GHZ.Five
abbrev F := ZMod 5

variable {V : Type} [AddCommGroup V] [Module F V] {B : Finset V}

def step (B : Finset V) (d : V) := ∃ z ∈ B, z-d ∈ B ∧ z+d ∈ B

def progressions (B : Finset V) := ∀ d, step B d

def directions (B : Finset V) :=
  ∀ d : V, ∃ (z : V) (a b c : F), a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
   z + a • d ∈ B ∧ z + b • d ∈ B ∧ z + c • d ∈ B

def full (B : Finset V) := ∀ d : V, ∃ x ∈ B, ∃ y ∈ B, x+y ∈ B ∧ x-y=d

def expand (B : Finset V) := B ∪ B.image (fun x => x+x)

omit [Module F V] in
lemma small : (expand B).card ≤ 2*B.card := by
  apply (card_union_le _ _).trans
  have h : (B.image (fun x => x+x)).card ≤ B.card := card_image_le
  omega

omit [Module F V] in
lemma orig {x} (h : x ∈ B) : x ∈ expand B := mem_union_left _ h

omit [Module F V] in
lemma dbl {x} (h : x ∈ B) : x+x ∈ expand B :=
  mem_union_right _ (mem_image_of_mem (fun x => x+x) h)

set_option maxHeartbeats 800000 in
lemma scalar : ∀ a b c : F, a ≠ b → b ≠ c → c ≠ a →
    ∃ t ∈ ({a,b,c} : Finset F), ∃ k ∈ ({1,2} : Finset F),
      t-k ∈ ({a,b,c} : Finset F) ∧ t+k ∈ ({a,b,c} : Finset F) := by
  decide +kernel

lemma times_four (x : V) : x+x+(x+x) = -x := by
  have h : (1+1+(1+1) : F) = -1 := by decide
  simpa only [add_smul, one_smul, neg_smul] using congrArg (fun k : F => k • x) h

lemma of_line (h : directions B) (d : V) : step B d ∨ step B (d+d) := by
  obtain ⟨z,a,b,c,hab,hbc,hca,ha,hb,hc⟩ := h d
  obtain ⟨t,ht,k,hk,h₁,h₂⟩ := scalar a b c hab hbc hca
  have good (s) (hs : s ∈ ({a,b,c} : Finset F)) : z+s • d ∈ B := by
    simp only [mem_insert,mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> assumption
  have hp : step B (k • d) := by
    refine ⟨_,good t ht,?_,?_⟩
    · rw [add_sub_assoc, ← sub_smul]; exact good _ h₁
    · rw [add_assoc, ← add_smul]; exact good _ h₂
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · left; simpa only [one_smul] using hp
  · right; rw [show (2 : F) = 1+1 by decide,add_smul,one_smul] at hp; exact hp

lemma from_lines (h : directions B) : progressions (expand B) := by
  intro d
  rcases of_line h d with ⟨z,hz,hl,hr⟩ | ⟨z,hz,hl,hr⟩
  · exact ⟨z,orig hz,orig hl,orig hr⟩
  refine ⟨z+z,dbl hz,?_,?_⟩
  · have he := dbl hr
    rw [add_add_add_comm z _ z, times_four, ← sub_eq_add_neg] at he
    exact he
  · have he := dbl hl
    rw [sub_add_sub_comm, times_four, sub_neg_eq_add] at he
    exact he

lemma to_lines (h : progressions B) : directions B := by
  intro d
  obtain ⟨z,hz,hl,hr⟩ := h d
  refine ⟨z,0,-1,1,by decide,by decide,by decide,?_,?_,?_⟩
  · simpa only [zero_smul,add_zero] using hz
  · simpa only [neg_smul,one_smul,← sub_eq_add_neg] using hl
  · simpa only [one_smul] using hr

omit [Module F V] in
lemma from_full (h : full B) : progressions (expand B) := by
  intro d
  obtain ⟨x,hx,y,hy,hs,rfl⟩ := h d
  refine ⟨_,orig hs,?_,?_⟩
  · rw [show x+y-(x-y)=y+y by abel]; exact dbl hy
  · rw [show x+y+(x-y)=x+x by abel]; exact dbl hx

lemma to_full (h : progressions B) : full (expand B) := by
  intro d
  let a := -(d+d)
  obtain ⟨z,hz,hl,hr⟩ := h a
  refine ⟨_,orig hr,_,orig hl,?_,?_⟩
  · rw [show z+a+(z-a)=z+z by abel]; exact dbl hz
  · rw [show z+a-(z-a)=a+a by abel]
    unfold a
    rw [← neg_add, times_four,neg_neg]

def all_test (θ : ℝ) :=
  ∀ (W : Type) [AddCommGroup W] [Module F W] [Fintype W] (A : Finset W),
    full A → log (Fintype.card W) ≤ θ * log A.card

def step_test (θ : ℝ) :=
  ∀ (W : Type) [AddCommGroup W] [Module F W] [Fintype W] (A : Finset W),
    progressions A → log (Fintype.card W) ≤ θ * log A.card

def line_test (θ : ℝ) :=
  ∀ (W : Type) [AddCommGroup W] [Module F W] [Fintype W] (A : Finset W),
    directions A → log (Fintype.card W) ≤ θ * log (2*(A.card:ℝ))

def liftSet (B : Finset V) (k : ℕ) :=
  univ.image fun f : Fin k → ↥B => fun i => (f i).1

omit [Module F V] [AddCommGroup V] in
lemma lift_card (k : ℕ) : (liftSet B k).card = B.card^k := by
  have hi : Function.Injective (fun f : Fin k → ↥B => fun i => (f i).1) :=
    fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  simp [liftSet,card_image_of_injective _ hi]

omit [Module F V] [AddCommGroup V] in
lemma lift_mem {k : ℕ} {f : Fin k → V} (h : ∀ i, f i ∈ B) : f ∈ liftSet B k :=
  mem_image.mpr ⟨fun i => ⟨f i,h i⟩,mem_univ _,rfl⟩

omit [Module F V] in
lemma step_power (h : progressions B) (k : ℕ) : progressions (liftSet B k) := by
  intro d
  have he (i) : ∃ z ∈ B, z-d i ∈ B ∧ z+d i ∈ B := h (d i)
  choose z hz hz' using he
  exact ⟨z,lift_mem hz,lift_mem fun i => (hz' i).1,lift_mem fun i => (hz' i).2⟩

omit [Module F V] in
lemma full_power (h : full B) (k : ℕ) : full (liftSet B k) := by
  intro d
  choose x hx hy using fun i => h (d i)
  choose y hy hs using hy
  exact ⟨x,lift_mem hx,y,lift_mem hy,lift_mem fun i => (hs i).1,funext fun i => (hs i).2⟩

variable {θ : ℝ}
omit [Module F V] [AddCommGroup V] in
lemma scale [Fintype V] (hp : 0 < B.card) (h : ∀ k : ℕ,
    log (Fintype.card (Fin k → V)) ≤ θ * log (2*((liftSet B k).card:ℝ))) :
    log (Fintype.card V) ≤ θ * log B.card := by
  by_contra! hn
  have hd := sub_pos.mpr hn
  obtain ⟨k,hk⟩ := exists_nat_gt (θ * log 2 / (log (Fintype.card V) - θ * log B.card))
  have ht := h k
  rw [Fintype.card_fun,Fintype.card_fin,lift_card,Nat.cast_pow,Nat.cast_pow,
      log_pow,log_mul (by norm_num) (by positivity),log_pow] at ht
  linarith only [ht,(div_lt_iff₀ hd).mp hk]

omit [Module F V] in
lemma grow (hw : 0 ≤ θ) (hp : 0 < B.card) :
    θ * log (expand B).card ≤ θ * log (2*(B.card:ℝ)) := by
  have he := hp.trans_le (card_le_card (show B ⊆ expand B from fun _ hx => orig hx))
  exact mul_le_mul_of_nonneg_left (log_le_log (by exact_mod_cast he)
    (by exact_mod_cast (small (B:=B)))) hw

theorem all_step (hw : 0 ≤ θ) : all_test θ ↔ step_test θ := by
  constructor
  · intro W H _ _ _ A ha
    obtain ⟨z,hz,_⟩ := ha 0
    have hp := card_pos.mpr (show A.Nonempty from ⟨z,hz⟩)
    apply scale hp
    intro k
    apply (W _ _ (to_full (step_power ha k))).trans
    exact grow hw (by rw [lift_card]; positivity)
  · intro W H _ _ _ A ha
    obtain ⟨z,hz,_⟩ := ha 0
    have hp := card_pos.mpr (show A.Nonempty from ⟨z,hz⟩)
    apply scale hp
    intro k
    apply (W _ _ (from_full (full_power ha k))).trans
    exact grow hw (by rw [lift_card]; positivity)

theorem step_line (hw : 0 ≤ θ) : step_test θ ↔ line_test θ := by
  constructor
  · intro W H _ _ _ A ha
    obtain ⟨z,a,b,c,_,_,_,hz,_⟩ := ha 0
    exact (W _ _ (from_lines ha)).trans (grow hw (card_pos.mpr ⟨_,hz⟩))
  · intro W H _ _ _ A ha
    obtain ⟨z,hz,_⟩ := ha 0
    apply scale (card_pos.mpr (show A.Nonempty from ⟨z,hz⟩))
    intro k
    exact W _ _ (to_lines (step_power ha k))

theorem exact_lines : all_test target ↔ line_test target :=
  (all_step target_range.1).trans (step_line target_range.1)

end GHZ.Five
