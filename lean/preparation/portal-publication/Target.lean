import Mathlib

abbrev HardinA229633Target.Row (q k : ℕ) := Fin k → Fin q

/-- Column pairs of the horizontal bonds within a row. -/
def HardinA229633Target.horizontal : Finset (Fin 4 × Fin 4) :=
  Finset.univ.image fun j : Fin 3 => (j.castSucc, j.succ)

/-- Column pairs from one row to the next along the antidiagonal. -/
def HardinA229633Target.antidiagonal : Finset (Fin 4 × Fin 4) :=
  Finset.univ.image fun j : Fin 3 => (j.succ, j.castSucc)

/-- Both diagonal directions between successive rows. -/
def HardinA229633Target.between : Finset (Fin 4 × Fin 4) :=
  HardinA229633Target.antidiagonal ∪ HardinA229633Target.antidiagonal.image Prod.swap

def HardinA229633Target.bondDefects {q k : ℕ} (E : Finset (Fin k × Fin k))
    (r t : HardinA229633Target.Row q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def HardinA229633Target.tailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    HardinA229633Target.Row q k → List (HardinA229633Target.Row q k) → ℕ
  | _, [] => 0
  | r, t :: ts => HardinA229633Target.bondDefects V r t +
      HardinA229633Target.bondDefects H t t + HardinA229633Target.tailDefects H V t ts

def HardinA229633Target.defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (HardinA229633Target.Row q k) → ℕ
  | [] => 0
  | r :: rs => HardinA229633Target.bondDefects H r r + HardinA229633Target.tailDefects H V r rs

/-- Every smaller label must have appeared at an earlier position. -/
def HardinA229633Target.Canonical {C : Type*} [LT C] {k : ℕ} (P : C → Fin k) : Prop :=
  ∀ i b, b < P i → ∃ j, j < i ∧ P j = b

/-- The canonical array count for exactly two monochromatic bonds. -/
def HardinA229633Target.a (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin n × Fin 4 → Fin 3 =>
    @HardinA229633Target.Canonical (Fin n × Fin 4)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by unfold HardinA229633Target.Canonical; infer_instance
  (Finset.univ.filter fun A : Fin n × Fin 4 → Fin 3 =>
    HardinA229633Target.defects HardinA229633Target.horizontal HardinA229633Target.between
      (List.ofFn fun i j => A (i, j)) = 2 ∧
    (@HardinA229633Target.Canonical (Fin n × Fin 4)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

/-- The recurrence at every index at least ten. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (HardinA229633Target.a (n + 10) : ℤ) =
      21 * HardinA229633Target.a (n + 9) - 159 * HardinA229633Target.a (n + 8) +
      511 * HardinA229633Target.a (n + 7) - 636 * HardinA229633Target.a (n + 6) +
      336 * HardinA229633Target.a (n + 5) - 64 * HardinA229633Target.a (n + 4)
