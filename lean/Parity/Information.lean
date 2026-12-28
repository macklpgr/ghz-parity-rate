import Parity.Typical
import Parity.Entropy

open Finset Real RepeatedGHZ Projections.ExactShin
open scoped Classical
noncomputable section
namespace GHZ

def Rate (θ : ℝ) := ∀ n, ∀ f g h : Bits n → Bits n,
  log (winning f g h).card ≤ θ * (n * log 2)

def Information (θ : ℝ) := ∀ T : Sample,
  3*T.J ≤ θ*(T.P 0+T.P 1+T.P 2) + (4-θ)*(T.A 0+T.A 1+T.A 2)

variable {Ω X I : Type} [Fintype Ω] [Fintype I]
def Law.asProb (p : Law Ω) : FinProb Ω where
  supp := univ
  w := p.w
  nonneg i := (p.pos i).le
  total := p.total
  outside i h := absurd (mem_univ i) h

lemma Law.entropy (p : Law Ω) (f : Ω → X) : p.H f = ent p.asProb f := by
  rw [ent_avg]
  simp only [FinProb.avg,FinProb.push,Law.asProb,Law.H,Law.info,Law.mass,sum_filter]

lemma Sample.joint_le (T : Sample) :
    T.J ≤ T.P 0 + T.A 0 + (T.P 1 + T.A 1) := by
  let P := T.law.asProb
  have h := ent_submod (P:=P) (f:=T.row 0) (g:=T.row 1) (z:=fun _ => ())
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  have he : ent P (fun i => (T.row 0 i,T.row 1 i)) = ent P id := by
    apply ent_eq_of_equiv
    intro i _ j _
    exact ⟨fun e => T.unique j i (Prod.mk.inj e).1 (Prod.mk.inj e).2,
      fun e => by change i=j at e; rw [e]⟩
  rw [he,ent_const,sub_zero] at h
  unfold Sample.J Sample.P Sample.A Law.A
  rw [T.law.entropy id,T.law.entropy (T.row 0),T.law.entropy (T.row 1)]
  unfold P at h
  linarith only [h]

lemma bits_needed (z : ℝ) (hz : 0 ≤ z) :
    ∃ k : ℕ, z ≤ k*log 2 ∧ k*log 2 ≤ z + log 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let k := ⌈z / log 2⌉₊
  refine ⟨k,(div_le_iff₀ h2).mp (Nat.le_ceil _),?_⟩
  have hl : (k:ℝ) < z/log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h := (lt_div_iff₀ h2).mp (sub_lt_iff_lt_add.mpr hl)
  linarith

lemma overhead {z : ℝ} {k : ℕ} (h : z + 4*log 2 ≤ k*log 2) :
    12*⌊exp z⌋₊ ≤ 2^k := by
  have h' : 16*exp z ≤ (2:ℝ)^k := by
    rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_exp,log_pow,show log 16 = 4*log 2 by
        convert log_pow (2:ℝ) 4 using 1 <;> norm_num]
    linarith
  have hu := Nat.floor_le (exp_pos z).le
  exact_mod_cast (show 12*(⌊exp z⌋₊:ℝ) ≤ 2^k by linarith [exp_pos z])

variable {θ : ℝ}
lemma use_rate {a b c : Ω → Words I} {P K k l : ℕ} [Nonempty Ω]
    (H : Rate θ) (C : Cloud a b c P K)
    (hk : 12*K ≤ 2^k) (hp : 12*P ≤ 2^(k+l)) :
    log (Fintype.card Ω) ≤ log 2 + 4*(k*log 2) + θ*(l*log 2) := by
  obtain ⟨f,g,h,hw⟩ := compress C hk hp
  have hΩ := Fintype.card_pos (α:=Ω)
  have hpw : (winning f g h).card ≠ 0 := by
    intro he
    rw [he,mul_zero] at hw
    omega
  have hh := log_le_log (show 0 < (Fintype.card Ω:ℝ) by positivity)
    (Nat.cast_le (α:=ℝ) |>.mpr hw)
  push_cast at hh
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow, show log 16 = 4*log 2 by
        convert log_pow (2:ℝ) 4 using 1 <;> norm_num] at hh
  linarith only [hh,H _ f g h]

lemma Sample.approx (T : Sample) {p a t : ℝ}
    (H : Rate θ) (h0 : 0 ≤ θ) (h2 : θ ≤ 2)
    (hp : ∀ j, T.P j = p) (ha : ∀ j, T.A j = a) (hap : a ≤ p)
    (ht : 0 < t) (hv : 2*T.V < t^2) :
    T.J ≤ θ*p + (4-θ)*a + 9*t + 24*log 2 := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hapos : 0 ≤ a := by rw [← ha 0]; exact T.law.A_nonneg _
  obtain ⟨k,hk,hk'⟩ := bits_needed (a+2*t+4*log 2) (by positivity)
  obtain ⟨l,hl,hl'⟩ := bits_needed (p-a) (sub_nonneg.mpr hap)
  have cap (j) : Caps (T.restrict t j) ⌊exp (p+t)⌋₊ ⌊exp (a+2*t)⌋₊ := by
    refine ⟨Nat.le_floor ?_,fun u => Nat.le_floor ?_⟩
    · simpa only [hp] using T.small_low ht j
    · simpa only [ha] using T.small_fibre ht j u
  have C : Cloud (T.restrict t 0) (T.restrict t 1) (T.restrict t 2)
      ⌊exp (p+t)⌋₊ ⌊exp (a+2*t)⌋₊ :=
    ⟨fun i => T.zero i.val,fun i j e f => Subtype.ext (T.unique _ _ e f),cap 0,cap 1,cap 2⟩
  obtain ⟨hn,hs⟩ := T.size ht hv
  have : Nonempty ↥(T.regular t) := hn.to_subtype
  have hu := use_rate (l:=l) H C (overhead hk) (overhead (by push_cast; linarith))
  rw [Fintype.card_coe] at hu
  linarith only [hs,hu,hk',mul_le_mul_of_nonneg_left hl' h0,
    mul_le_mul_of_nonneg_right h2 hlog.le]

lemma Sample.balanced (T : Sample) {p a : ℝ} (H : Rate θ) (h0 : 0 ≤ θ) (h2 : θ ≤ 2)
    (hp : ∀ j, T.P j = p) (ha : ∀ j, T.A j = a) :
    T.J ≤ θ*p + (4-θ)*a := by
  rcases le_total p a with hap|hap
  · have hu := T.joint_le
    simp only [hp,ha] at hu
    linarith only [hu,mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hap)]
  by_contra! h
  let e := (T.J-(θ*p+(4-θ)*a))/10
  have he : 0 < e := by unfold e; linarith
  have hlog : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2*T.V/e^2) (24*log 2/e))
  obtain ⟨hn₁,hn₂⟩ := max_lt_iff.mp hn
  have hnn : 0 < (n:ℝ) := lt_trans (by positivity) hn₂
  obtain ⟨U,hj,hv,hp',ha'⟩ := T.copies n (by exact_mod_cast hnn)
  have hv' : 2*U.V < (n*e)^2 := by
    rw [hv]
    linarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity)).mp hn₁) hnn]
  have hh := U.approx H h0 h2 (fun j => (hp' j).trans (congrArg _ (hp j)))
    (fun j => (ha' j).trans (congrArg _ (ha j))) (mul_le_mul_of_nonneg_left hap hnn.le)
    (mul_pos hnn he) hv'
  rw [hj] at hh
  have hl := (div_lt_iff₀ he).mp hn₂
  unfold e at hh hl
  linarith only [hh,hl]

theorem info_of_rate (h0 : 0 ≤ θ) (h2 : θ ≤ 2) (H : Rate θ) : Information θ := by
  intro T
  obtain ⟨hj,hp,ha⟩ := T.cyclic_values
  rw [←hj]
  exact T.cyclic.balanced H h0 h2 hp ha

end GHZ
