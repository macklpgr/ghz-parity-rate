import Parity.Powers

/-! Check the converse on the actual GHZ game. -/
open Finset RepeatedGHZ
open scoped Classical
noncomputable section
namespace GHZ
variable {n : ℕ}

lemma question_enc (f : Bits n → Bits n) (x : Bits n) :
    question (enc f x) = x := funext fun _ => bit_code _ _

lemma enc_caps {Ω : Type} [Fintype Ω] (f : Bits n → Bits n) (x : Ω → Bits n) :
    Caps (fun i => enc f (x i)) (2^n) 1 := by
  constructor
  · have hs : low (fun i => enc f (x i)) ⊆ univ.image (fun z => twice (enc f z)) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨x i,mem_univ _,rfl⟩
    exact (card_le_card hs).trans (card_image_le.trans (by simp [Bits]))
  · intro u
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    obtain ⟨hz,ez⟩ := mem_filter.mp hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    have he := question_eq.mpr (ey.trans ez.symm)
    simp only [question_enc] at he
    rw [he]

theorem game_of_packing {d R : ℕ} (H : PackingBound d R) : GameBound d R := by
  intro n f g h
  let Ω := ↥(winning f g h)
  let x (i : Ω) := i.val.1
  let y (i : Ω) := i.val.2
  let z (i : Ω) := third (x i) (y i)
  let a (i : Ω) := enc f (x i)
  let b (i : Ω) := enc g (y i)
  let c (i : Ω) := enc h (z i)
  have C : Cloud a b c (2^(0+n)) (2^0) := by
    rw [zero_add,pow_zero]
    refine ⟨?_,?_,enc_caps f x,enc_caps g y,enc_caps h z⟩
    · intro i
      have hw : wins f g h i.val := (mem_filter.mp i.property).2
      exact funext fun j => code_zero _ _ _ _ _ (hw j)
    · intro i j ha hb
      have ex := congrArg question ha
      have ey := congrArg question hb
      simp only [a,b,question_enc] at ex ey
      exact Subtype.ext (Prod.ext ex ey)
  have ht := H (Fin n) Ω a b c 0 n C
  simpa only [Ω,Fintype.card_coe,pow_zero,one_pow,one_mul] using ht

theorem equivalence {d R : ℕ} (hr : 0 < R) :
    GameBound d R ↔ PackingBound d R := ⟨packing_of_game hr,game_of_packing⟩

/-- A candidate in ANY dimension with 2^(k+l) parity classes per color
and 2^k representatives per class suffices. The arbitrary coordinate type
allows taking many copies of a small pattern. -/
theorem exact_test :
    (∀ n, ∀ f g h : Bits n → Bits n, (winning f g h).card ^ 2 ≤ 12^n) ↔
    ∀ (I Ω : Type) [Fintype I] [Fintype Ω] (a b c : Ω → Words I) (k l : ℕ),
      Cloud a b c (2^(k+l)) (2^k) → Fintype.card Ω ^ 2 ≤ (16^k)^2 * 12^l :=
  equivalence (by decide : 0 < 12)

end GHZ
