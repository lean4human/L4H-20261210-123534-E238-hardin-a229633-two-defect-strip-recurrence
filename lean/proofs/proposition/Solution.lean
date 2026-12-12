-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229633Strip

open D5.S3.StatisticalMechanics.Potts.CrossedStripDefects
open D5.S3.StatisticalMechanics.Potts.StripDefects

private theorem hardinA229633TailDefects_eq {q k : ℕ}
    (H V : Finset (Fin k × Fin k)) (r : HardinA229633Target.Row q k)
    (rows : List (HardinA229633Target.Row q k)) :
    HardinA229633Target.tailDefects H V r rows = DefectTransfer.tailDefects H V r rows := by
  induction rows generalizing r with
  | nil => rfl
  | cons t ts ih =>
    simp only [HardinA229633Target.tailDefects, DefectTransfer.tailDefects, ih] <;> rfl

private theorem hardinA229633Defects_eq {q k : ℕ}
    (H V : Finset (Fin k × Fin k)) (rows : List (HardinA229633Target.Row q k)) :
    HardinA229633Target.defects H V rows = DefectTransfer.defects H V rows := by
  cases rows with
  | nil => rfl
  | cons r rs =>
    simp only [HardinA229633Target.defects, DefectTransfer.defects,
      hardinA229633TailDefects_eq] <;> rfl

private theorem hardinA229633Count_eq (n : ℕ) :
    HardinA229633Target.a n = HardinA229633Strip.a n := by
  let canonical (A : Fin n × Fin 4 → Fin 3) : Prop :=
    @HardinA229633Target.Canonical (Fin n × Fin 4)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A
  have samePredicate (A : Fin n × Fin 4 → Fin 3) :
      (HardinA229633Target.defects HardinA229633Target.horizontal HardinA229633Target.between
          (List.ofFn fun i j => A (i, j)) = 2 ∧ canonical A) ↔
      (DefectTransfer.defects HardinA229633Target.horizontal HardinA229633Target.between
          (List.ofFn fun i j => A (i, j)) = 2 ∧ canonical A) := by
    rw [hardinA229633Defects_eq]
  unfold HardinA229633Target.a HardinA229633Strip.a
  apply congrArg Finset.card
  refine Finset.ext fun A => ?_
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using! samePredicate A

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n
  simpa only [hardinA229633Count_eq] using HardinA229633Strip.result n
