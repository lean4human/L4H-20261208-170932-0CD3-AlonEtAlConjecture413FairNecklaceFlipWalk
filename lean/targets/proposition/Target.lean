import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Relation

/-- The positions of a single colour in the open necklace. -/
def FairNecklace.fibre {n k : ℕ} (colour : Fin n → Fin k) (c : Fin k) : Finset (Fin n) :=
  Finset.univ.filter fun i => colour i = c

/-- A contains the beads of the first share. The second share is its complement. -/
def FairNecklace.fair {n k : ℕ} (colour : Fin n → Fin k) (A : Finset (Fin n)) : Prop :=
  ∀ c, (A.filter fun i => colour i = c).card =
    (FairNecklace.fibre colour c \ (A.filter fun i => colour i = c)).card

/-- Count the changes between consecutive entries of a linear assignment word. -/
def FairNecklace.cutCount : List Bool → ℕ
  | [] => 0
  | side :: rest => FairNecklace.cutCount rest +
    (match rest.head? with
     | none => 0
     | some next => if side = next then 0 else 1)

def FairNecklace.cuts {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  FairNecklace.cutCount (List.ofFn fun i => decide (i ∈ A))

/-- A vertex of the flip graph with cut budget `r`. -/
abbrev FairNecklace.Bisection {n k : ℕ} (colour : Fin n → Fin k) (r : ℕ) :=
  {A : Finset (Fin n) // FairNecklace.fair colour A ∧ FairNecklace.cuts A ≤ r}

/-- Exchange two same-colour beads from opposite shares. -/
def FairNecklace.flip {n k r : ℕ} {colour : Fin n → Fin k}
    (A B : FairNecklace.Bisection colour r) : Prop :=
  ∃ i j, colour i = colour j ∧ i ∈ A.val ∧ j ∉ A.val ∧
    B.val = insert j (A.val.erase i)

/-- Alon–Grabarz–Grytczuk–Więcławska, arXiv:2612.09956v1, Conjecture 4.13. -/
def wishpool_target_prop : Prop :=
  ∀ (n k : ℕ) (colour : Fin n → Fin k),
    (∀ c, Even (FairNecklace.fibre colour c).card) →
    ∃ A B : FairNecklace.Bisection colour (k + 1),
      B.val = A.valᶜ ∧ Relation.ReflTransGen FairNecklace.flip A B
