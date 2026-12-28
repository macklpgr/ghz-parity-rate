import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

/-! The repeated GHZ game with its coordinatewise OR predicate. Each question
pair is uniform on two bit strings, and each player sees just one string. -/
namespace RepeatedGHZ

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Lift (n : ℕ) := Fin n → ZMod 4
variable {n : ℕ}

def third (x y : Bits n) : Bits n := fun i => x i ^^ y i

def wins (f g h : Bits n → Bits n) (p : Bits n × Bits n) : Prop :=
  ∀ i, (f p.1 i ^^ g p.2 i ^^ h (third p.1 p.2) i) = (p.1 i || p.2 i)

open Classical in
noncomputable def winning (f g h : Bits n → Bits n) :=
  Finset.univ.filter (wins f g h)

def code (x a : Bool) : ZMod 4 :=
  (if x then 1 else 0) + (if a then 2 else 0)

def enc (f : Bits n → Bits n) (x : Bits n) : Lift n := fun i => code (x i) (f x i)

end RepeatedGHZ
