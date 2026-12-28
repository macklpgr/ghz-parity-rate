import Parity.Converse

/-! A finite exact obstruction to extending the coefficient 5/24. -/
open Finset Real
namespace GHZ.Table

abbrev Atom := Fin 14
def x : Atom → ℕ := ![0,0,0, 1,1,1,1, 2,2,2,2, 3,3,3]
def y : Atom → ℕ := ![2,3,4, 1,2,3,4, 0,1,2,3, 0,1,2]
def w : Atom → ℕ := ![5,11,1, 11,106,50,1, 1,50,106,11, 1,11,5]

def X (i : Atom) : ZMod 8 := x i
def Y (i : Atom) : ZMod 8 := y i

lemma wpos : ∀ i, 0 < w i := by decide
lemma total : ∑ i, w i = 370 := by rw [←List.sum_ofFn]; decide

variable {B : Type} [DecidableEq B] (f : Atom → B)

def count (i : Atom) := (List.ofFn fun j => if f j = f i then w j else 0).sum
def K := (List.ofFn fun i => (count f i)^(w i)).prod

lemma count_pos (i : Atom) : 0 < count f i := by
  rw [count,List.sum_ofFn]
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_univ _,by simpa using wpos i⟩

lemma Kpos : 0 < (K f:ℝ) := by
  rw [K,List.prod_ofFn]
  exact_mod_cast (prod_pos fun i _ => pow_pos (count_pos f i) (w i))

noncomputable def law : Law Atom where
  w i := (w i : ℝ)/370
  pos i := by have := wpos i; positivity
  total := by
    simp only [div_eq_mul_inv,←sum_mul,←Nat.cast_sum,total]
    norm_num

lemma mass (i : Atom) : law.mass f (f i) = (count f i:ℝ)/370 := by
  simp only [Law.mass,law,count,List.sum_ofFn,Nat.cast_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases h : f j = f i <;> simp [h]

lemma exact_H : 370 * law.H f = 370 * log 370 - log (K f) := by
  have hw : ∑ i, (w i:ℝ) = 370 := by exact_mod_cast total
  have ht (i : Atom) (_ : i ∈ univ) : ((count f i:ℝ)^w i) ≠ 0 := by
    have := count_pos f i
    positivity
  rw [K,List.prod_ofFn,Nat.cast_prod]
  simp only [Nat.cast_pow,log_prod ht,log_pow]
  conv_rhs => lhs; lhs; rw [←hw]
  rw [sum_mul,←sum_sub_distrib,Law.H,mul_sum]
  apply sum_congr rfl
  intro i _
  have hi := count_pos f i
  rw [Law.info,mass,log_div (by positivity) (by norm_num)]
  change 370 * (w i / (370:ℝ) * _) = _
  ring

def XY (i : Atom) := (X i,Y i)
def S (i : Atom) := X i + Y i
def D (i : Atom) := X i - Y i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma below :
    370^(19*370) * K XY^19 * K D^5 < (K X*K Y)^16 * K S^11 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma above :
    (K X*K Y)^260 * K S^179 < 370^(309*370) * K XY^309 * K D^81 := by
  decide +kernel

attribute [local irreducible] K X Y S D XY law
lemma gap (a b c d x y s j l : ℕ)
    (hx : 0 < (x:ℝ)) (hy : 0 < (y:ℝ)) (hs : 0 < (s:ℝ))
    (hj : 0 < (j:ℝ)) (hl : 0 < (l:ℝ)) :
    log (↑((x*y)^b * s^c : ℕ) : ℝ) - log (↑(370^(a*370) * j^a * l^d : ℕ) : ℝ) =
      b*(log x+log y)+c*log s - (a*370*log 370 + a*log j + d*log l) := by
  push_cast
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul hx.ne' hy.ne',log_pow,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow]
  push_cast
  rfl

lemma score (a b c d : ℕ) (balance : b+b+c = a+(a+d)) :
    log (↑((K X*K Y)^b * K S^c : ℕ) : ℝ) -
      log (↑(370^(a*370) * K XY^a * K D^d : ℕ) : ℝ) =
    370*(a*law.H XY + d*law.H D - (b*(law.H X+law.H Y) + c*law.H S)) := by
  rw [gap _ _ _ _ _ _ _ _ _ (Kpos X) (Kpos Y) (Kpos S) (Kpos XY) (Kpos D)]
  have e : (b:ℝ)+b+c = a+(a+d) := by exact_mod_cast balance
  have he := congrArg (fun v => v * (370 * log 370)) e
  linarith only [he,congrArg (fun v => (a:ℝ)*v) (exact_H XY),
      congrArg (fun v => (d:ℝ)*v) (exact_H D),congrArg (fun v => (b:ℝ)*v) (exact_H X),
      congrArg (fun v => (b:ℝ)*v) (exact_H Y),congrArg (fun v => (c:ℝ)*v) (exact_H S)]


lemma growth {m n : ℕ} (h : 0 < m) (e : m < n) : log m < log n :=
  log_lt_log (by exact_mod_cast h) (by exact_mod_cast e)

theorem obstruction :
    16*(law.H X+law.H Y) + 11*law.H S < 19*law.H XY + 5*law.H D := by
  have h := growth (by decide +kernel) below
  have he := score 19 16 11 5 (by decide)
  norm_num only [Nat.cast_ofNat] at he
  linarith only [h,he]

theorem safe :
    309*law.H XY + 81*law.H D < 260*(law.H X+law.H Y) + 179*law.H S := by
  have h := growth (by decide +kernel) above
  have he := score 309 260 179 81 (by decide)
  norm_num only [Nat.cast_ofNat] at he
  linarith only [h,he]

end GHZ.Table
