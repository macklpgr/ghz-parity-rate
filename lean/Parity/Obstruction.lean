import Parity.Table

/-! The exact same obstruction lives in the integers. The deficit is
positive at the conjectured coefficient in both ambient groups. -/
open Real Projections.ExactShin
namespace GHZ.Table
noncomputable section
def gain (u v : ℝ) (s j d : ℝ) (c : ℝ) :=
  2/3*(u+v+s)-j - c*(s+d-j)

lemma coefficient : 2-target < (27:ℝ)/130 := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have h := log_lt_log (by positivity : (0:ℝ) < 2^103)
    (by norm_num : (2:ℝ)^103 < 3^65)
  rw [log_pow,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have he : log 12 = log 3 + 2 * log 2 := by
    rw [show (12:ℝ)=3*2^2 by norm_num,log_mul (by positivity) (by positivity),log_pow]
    norm_num
  unfold target
  rw [sub_lt_comm,lt_div_iff₀ (by positivity)]
  linarith only [he,h]

theorem cyclic_eight :
    gain (law.H X) (law.H Y) (law.H S) (law.H XY) (law.H D) (5/24) < 0 ∧
    0 < gain (law.H X) (law.H Y) (law.H S) (law.H XY) (law.H D) (2-target) := by
  have h : 0 < law.H S+law.H D-law.H XY := by linarith only [obstruction,safe]
  unfold gain
  constructor
  · linarith only [obstruction]
  · linarith only [safe,mul_lt_mul_of_pos_right coefficient h]

def xi (i : Atom) : ℤ := x i
def yi (i : Atom) : ℤ := y i

lemma equal_H {α β : Type} {a : Atom → α} {b : Atom → β}
    (he : ∀ i j, a i = a j ↔ b i = b j) : law.H a = law.H b := by
  rw [law.entropy,law.entropy]
  exact ent_eq_of_equiv (fun i _ j _ => he i j)

theorem integers :
    let s := fun i => xi i + yi i
    let j := fun i => (xi i,yi i)
    let d := fun i => xi i - yi i
    gain (law.H xi) (law.H yi) (law.H s) (law.H j) (law.H d) (5/24) < 0 ∧
    0 < gain (law.H xi) (law.H yi) (law.H s) (law.H j) (law.H d) (2-target) := by
  dsimp only
  rw [equal_H (a:=xi) (b:=X) (by decide +kernel),equal_H (a:=yi) (b:=Y) (by decide +kernel),
      equal_H (a:=fun i => xi i + yi i) (b:=S) (by decide +kernel),
      equal_H (a:=fun i => (xi i,yi i)) (b:=XY) (by decide +kernel),
      equal_H (a:=fun i => xi i - yi i) (b:=D) (by decide +kernel)]
  exact cyclic_eight

end
end GHZ.Table
