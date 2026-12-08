-- trureturing-ref: b89bb4cfce96ac716857dc8d6ff588befbf65ffd
import Target
import D5.S3.Combinatorics.FairDivision.Necklace.NecklaceFlipWalk

open D5.S3.Combinatorics.FairDivision.Necklace

private theorem cutCount_eq (word : List Bool) :
    FairNecklace.cutCount word = CutCompletion.cutCount word := by
  induction word with
  | nil => rfl
  | cons side rest ih =>
    rw [FairNecklace.cutCount, CutCompletion.cutCount, ih]
    cases rest with
    | nil => rfl
    | cons next tail => cases side <;> cases next <;> rfl

private theorem cuts_eq {n : ℕ} (A : Finset (Fin n)) :
    FairNecklace.cuts A = NecklaceFlipWalk.cuts A :=
  cutCount_eq (List.ofFn (FairCompletions.sign A))

private def toTarget {n k r : ℕ} {colour : Fin n → Fin k}
    (A : NecklaceFlipWalk.Bisection colour r) : FairNecklace.Bisection colour r :=
  ⟨A.val, A.property.1, (cuts_eq A.val).symm ▸ A.property.2⟩

private def toUpstream {n k r : ℕ} {colour : Fin n → Fin k}
    (A : FairNecklace.Bisection colour r) : NecklaceFlipWalk.Bisection colour r :=
  ⟨A.val, A.property.1, cuts_eq A.val ▸ A.property.2⟩

private theorem adj_toTarget {n k r : ℕ} {colour : Fin n → Fin k}
    (A B : NecklaceFlipWalk.Bisection colour r) :
    (NecklaceFlipWalk.flipGraph colour r).Adj A B ↔
      FairNecklace.flip (toTarget A) (toTarget B) :=
  NecklaceFlipWalk.flip_graph_adj_iff A B

private theorem upstream_iff : wishpool_target_prop ↔
    ∀ (n k : ℕ) (colour : Fin n → Fin k),
      (∀ c, Even (FairCompletions.fibre colour c).card) →
      ∃ A : NecklaceFlipWalk.Bisection colour (k + 1),
        Nonempty ((NecklaceFlipWalk.flipGraph colour (k + 1)).Walk
          A (NecklaceFlipWalk.complement A)) := by
  constructor
  · rintro target n k colour evenFibre
    obtain ⟨A, B, hcompl, walk⟩ := target n k colour evenFibre
    have endpoint : toUpstream B = NecklaceFlipWalk.complement (toUpstream A) :=
      Subtype.ext hcompl
    refine ⟨toUpstream A, ?_⟩
    rw [← endpoint]
    exact (SimpleGraph.reachable_iff_reflTransGen _ _).mpr
      (walk.lift toUpstream fun X Y step =>
        (NecklaceFlipWalk.flip_graph_adj_iff (toUpstream X) (toUpstream Y)).mpr step)
  · rintro upstream n k colour evenFibre
    obtain ⟨A, walk⟩ := upstream n k colour evenFibre
    refine ⟨toTarget A, toTarget (NecklaceFlipWalk.complement A), rfl, ?_⟩
    have reachable := (SimpleGraph.reachable_iff_reflTransGen _ _).mp walk
    exact reachable.lift toTarget fun X Y step => (adj_toTarget X Y).mp step

theorem wishpool_solution : wishpool_target_prop :=
  upstream_iff.mpr fun _ _ colour evenFibre =>
    NecklaceFlipWalk.exists_fair_flip_walk colour evenFibre
