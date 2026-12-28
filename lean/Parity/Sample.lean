import Parity.Law

open Finset Real
open scoped Classical
noncomputable section
namespace GHZ

/-- A law on distinct ordered pairs, annotated with their negative sum. -/
structure Sample where
  Ω : Type
  fin : Fintype Ω
  I : Type
  dim : Fintype I
  law : Law Ω
  row : Fin 3 → Ω → Words I
  zero : ∀ i, row 0 i + row 1 i + row 2 i = 0
  unique : ∀ i j, row 0 j = row 0 i → row 1 j = row 1 i → j = i

attribute [instance] Sample.fin Sample.dim
namespace Sample
variable (T U : Sample)

def P (j : Fin 3) := T.law.H (twice ∘ T.row j)
def A (j : Fin 3) := T.law.A (T.row j)
def J := T.law.H id
def V := T.law.V id + ∑ j, (T.law.V (T.row j) + T.law.V (twice ∘ T.row j))

def join (a : T.Ω → Words T.I) (b : U.Ω → Words U.I)
    (p : T.Ω × U.Ω) : Words (T.I ⊕ U.I) := Sum.elim (a p.1) (b p.2)

lemma join_eq (a : T.Ω → Words T.I) (b : U.Ω → Words U.I) (i j : T.Ω × U.Ω) :
    T.join U a b i = T.join U a b j ↔ a i.1 = a j.1 ∧ b i.2 = b j.2 := by
  constructor
  · intro h
    exact ⟨funext fun k => congrFun h (.inl k),funext fun k => congrFun h (.inr k)⟩
  · rintro ⟨hx,hy⟩
    unfold join
    rw [hx,hy]

def tensor : Sample where
  Ω := T.Ω × U.Ω
  I := T.I ⊕ U.I
  fin := inferInstance
  dim := inferInstance
  law := T.law.tensor U.law
  row j := T.join U (T.row j) (U.row j)
  zero i := by
    funext t
    cases t with
    | inl k => exact congrFun (T.zero i.1) k
    | inr k => exact congrFun (U.zero i.2) k
  unique i j e f := by
    obtain ⟨e₁,e₂⟩ := (T.join_eq U _ _ j i).mp e
    obtain ⟨f₁,f₂⟩ := (T.join_eq U _ _ j i).mp f
    exact Prod.ext (T.unique _ _ e₁ f₁) (U.unique _ _ e₂ f₂)

lemma twice_join (j : Fin 3) : twice ∘ (T.tensor U).row j =
    T.join U (twice ∘ T.row j) (twice ∘ U.row j) := by
  funext i k
  cases k <;> rfl

@[simp] lemma tensor_P (j : Fin 3) : (T.tensor U).P j = T.P j + U.P j := by
  unfold P
  rw [twice_join]
  exact (T.law.product U.law _ _ _ (T.join_eq U _ _)).1

@[simp] lemma tensor_A (j : Fin 3) : (T.tensor U).A j = T.A j + U.A j := by
  have h : (T.tensor U).law.H ((T.tensor U).row j) =
      T.law.H (T.row j) + U.law.H (U.row j) :=
    (T.law.product U.law _ _ _ (T.join_eq U _ _)).1
  unfold A Law.A
  rw [h]
  have hp := T.tensor_P U j
  unfold P at hp
  rw [hp]
  ring

@[simp] lemma tensor_J : (T.tensor U).J = T.J + U.J :=
  (T.law.product U.law id id id (fun _ _ => Prod.ext_iff)).1

@[simp] lemma tensor_V : (T.tensor U).V = T.V + U.V := by
  have hid : (T.tensor U).law.V id = T.law.V id + U.law.V id :=
    (T.law.product U.law id id id (fun _ _ => Prod.ext_iff)).2
  have hr (j : Fin 3) : (T.tensor U).law.V ((T.tensor U).row j) =
      T.law.V (T.row j) + U.law.V (U.row j) :=
    (T.law.product U.law _ _ _ (T.join_eq U _ _)).2
  have hp (j : Fin 3) : (T.tensor U).law.V (twice ∘ (T.tensor U).row j) =
      T.law.V (twice ∘ T.row j) + U.law.V (twice ∘ U.row j) := by
    rw [twice_join]
    exact (T.law.product U.law _ _ _ (T.join_eq U _ _)).2
  unfold V
  simp only [hid,hr,hp,sum_add_distrib]
  ring

lemma copies (n : ℕ) (hn : 0 < n) : ∃ U : Sample, U.J = n*T.J ∧ U.V = n*T.V ∧
    (∀ j, U.P j = n*T.P j) ∧ (∀ j, U.A j = n*T.A j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · exact ⟨T,by simp [h]⟩
    obtain ⟨U,hj,hv,hp,ha⟩ := ih (by omega)
    exact ⟨U.tensor T,by simp [hj,hv,hp,ha,add_mul]⟩

def rotate : Sample where
  Ω := T.Ω
  I := T.I
  fin := T.fin
  dim := T.dim
  law := T.law
  row j := T.row (j+1)
  zero i := by
    change T.row 1 i + T.row 2 i + T.row 0 i = 0
    rw [add_comm,←add_assoc,T.zero]
  unique i j e f := by
    change T.row 1 j = T.row 1 i at e
    change T.row 2 j = T.row 2 i at f
    apply T.unique _ _ _ e
    have h := (T.zero j).trans (T.zero i).symm
    rwa [e,f,add_left_inj,add_left_inj] at h

def cyclic := T.tensor (T.rotate.tensor T.rotate.rotate)

lemma cyclic_values :
    T.cyclic.J = 3*T.J ∧
    (∀ j, T.cyclic.P j = T.P 0 + T.P 1 + T.P 2) ∧
    (∀ j, T.cyclic.A j = T.A 0 + T.A 1 + T.A 2) := by
  have hj : T.rotate.J = T.J := rfl
  have hj' : T.rotate.rotate.J = T.J := rfl
  have hp (U : Sample) (j : Fin 3) : U.rotate.P j = U.P (j+1) := rfl
  have ha (U : Sample) (j : Fin 3) : U.rotate.A j = U.A (j+1) := rfl
  simp only [cyclic,tensor_J,tensor_P,tensor_A,hj,hj',hp,ha]
  have rot (f : Fin 3 → ℝ) : ∀ j, f j + (f (j+1) + f (j+1+1)) = f 0 + f 1 + f 2 := by
    intro j
    fin_cases j
    · change f 0 + (f 1 + f 2) = _
      ring
    · change f 1 + (f 2 + f 0) = _
      ring
    · change f 2 + (f 0 + f 1) = _
      ring
  exact ⟨by ring,rot T.P,rot T.A⟩

end Sample
end GHZ
