import Parity.Game
import Parity.Entropy

/-! The collision bound counts disjoint translates of a kernel. -/
open Finset RepeatedGHZ
open scoped Classical
noncomputable section
namespace GHZ
abbrev Words (I : Type) := I → ZMod 4
variable {I Ω : Type} [Fintype I] [Fintype Ω] {k l : ℕ}

abbrev Probe (I : Type) (k : ℕ) := Words I →+ Lift k

instance probeFinite : Fintype (Probe I k) :=
  Fintype.ofInjective (fun f : Probe I k => (f : Words I → Lift k))
    (fun f g h => by apply AddMonoidHom.ext; exact congrFun h)

def hits (k : ℕ) (x : Words I) : Finset (Probe I k) := univ.filter fun f => f x = 0

def move (i : I) (b : Bits k) : Probe I k where
  toFun x j := if b j then x i else 0
  map_zero' := by ext j; simp
  map_add' := by intros; ext j; simp; split <;> simp

lemma hits_le {x : Words I} (hx : x ≠ 0) (k : ℕ) :
    2^k * (hits k x).card ≤ Fintype.card (Probe I k) := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let shift (p : Bits k × ↥(hits k x)) : Probe I k := p.2.val + move i p.1
  have inj : Function.Injective shift := by
    rintro ⟨a,⟨f,hf⟩⟩ ⟨b,⟨g,hg⟩⟩ h
    change f + move i a = g + move i b at h
    have he := congrArg (fun t : Probe I k => t x) h
    have fz := (mem_filter.mp hf).2
    have gz := (mem_filter.mp hg).2
    simp only [AddMonoidHom.add_apply,fz,gz,zero_add] at he
    have hab : a = b := by
      funext j
      have hj := congrFun he j
      change (if a j then x i else (0 : ZMod 4)) = (if b j then x i else 0) at hj
      cases ha : a j <;> cases hb : b j <;> simp [ha,hb,hi,Ne.symm hi] at hj ⊢
    subst b
    have hfg := add_right_cancel h
    subst g
    rfl
  simpa only [Fintype.card_prod,Fintype.card_coe, Bits, Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin] using Fintype.card_le_of_injective _ inj

def twice {G : Type} [Add G] (x : G) := x+x

def letters (a : Ω → Words I) := univ.image a
def low (a : Ω → Words I) := (letters a).image twice
def fibre (a : Ω → Words I) (u : Words I) := {y ∈ letters a | twice y = u}

structure Caps (a : Ω → Words I) (P K : ℕ) : Prop where
  par : (low a).card ≤ P
  same : ∀ x, (fibre a x).card ≤ K

abbrev Seed (I : Type) (k l : ℕ) := Probe I k × Probe I l

def near (k l : ℕ) (a : Ω → Words I) (x : Words I) : Finset (Seed I k l) :=
  ((fibre a (twice x)).erase x).biUnion fun y =>
    hits k (y-x) ×ˢ (univ : Finset (Probe I l))

def far (k l : ℕ) (a : Ω → Words I) (x : Words I) : Finset (Seed I k l) :=
  ((low a).erase (twice x)).biUnion fun u =>
    hits k (u-twice x) ×ˢ hits l (u-twice x)

lemma union_scale {α β : Type} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (M N : ℕ) (h : ∀ x ∈ s, M * (t x).card ≤ N) :
    M * (s.biUnion t).card ≤ s.card*N := by
  refine (Nat.mul_le_mul_left M card_biUnion_le).trans ?_
  rw [mul_sum]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum h

variable {P K : ℕ} {a : Ω → Words I}
lemma near_le (hc : Caps a P K) (x : Words I) (k l : ℕ) :
    2^k*(near k l a x).card ≤ K*Fintype.card (Seed I k l) := by
  unfold near
  refine (union_scale _ _ _ (Fintype.card (Seed I k l)) ?_).trans
    (Nat.mul_le_mul_right _ ((card_erase_le ..).trans (hc.same _)))
  intro y hy
  rw [card_product,card_univ,Fintype.card_prod,← mul_assoc]
  exact Nat.mul_le_mul_right _ (hits_le (sub_ne_zero.mpr (ne_of_mem_erase hy)) k)

lemma far_le (hc : Caps a P K) (x : Words I) (k l : ℕ) :
    2^(k+l)*(far k l a x).card ≤ P*Fintype.card (Seed I k l) := by
  unfold far
  refine (union_scale _ _ _ (Fintype.card (Seed I k l)) ?_).trans
    (Nat.mul_le_mul_right _ ((card_erase_le ..).trans hc.par))
  intro y hy
  rw [card_product,Fintype.card_prod,pow_add,mul_mul_mul_comm]
  have hn := sub_ne_zero.mpr (ne_of_mem_erase hy)
  exact Nat.mul_le_mul (hits_le hn k) (hits_le hn l)

def bad (k l : ℕ) (a : Ω → Words I) (i : Ω) :=
  near k l a (a i) ∪ far k l a (a i)

lemma bad_small (hc : Caps a P K) (hk : 12*K ≤ 2^k) (hp : 12*P ≤ 2^(k+l)) (i : Ω) :
    6*(bad k l a i).card ≤ Fintype.card (Seed I k l) := by
  have hn : 12*(near k l a (a i)).card ≤ Fintype.card (Seed I k l) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^k by positivity)
    linarith only [near_le hc (a i) k l, Nat.mul_le_mul_right (Fintype.card (Seed I k l)) hk]
  have hf : 12*(far k l a (a i)).card ≤ Fintype.card (Seed I k l) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(k+l) by positivity)
    linarith only [far_le hc (a i) k l, Nat.mul_le_mul_right (Fintype.card (Seed I k l)) hp]
  unfold bad
  linarith only [hn,hf,card_union_le (near k l a (a i)) (far k l a (a i))]

lemma decode {r : Seed I k l} {i j : Ω} (good : r ∉ bad k l a i)
    (e : r.1 (a j) = r.1 (a i)) (f : twice (r.2 (a j)) = twice (r.2 (a i))) :
    a j = a i := by
  by_contra ne
  apply good
  have hj : a j ∈ letters a := mem_image_of_mem _ (mem_univ _)
  by_cases h : twice (a j) = twice (a i)
  · apply mem_union.mpr
    left
    exact mem_biUnion.mpr ⟨a j,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨hj,h⟩⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [map_sub,e,sub_self]⟩,mem_univ _⟩⟩
  · apply mem_union.mpr
    right
    refine mem_biUnion.mpr ⟨twice (a j),mem_erase.mpr ⟨h,mem_image_of_mem _ hj⟩,?_⟩
    unfold twice at f ⊢
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [map_sub,map_add,map_add,e,sub_self]⟩,
      mem_filter.mpr ⟨mem_univ _,by rw [map_sub,map_add,map_add,f,sub_self]⟩⟩

end GHZ
