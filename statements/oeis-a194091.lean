import Mathlib

/-!
# OEIS A194091: labeled biconnected squaregraphs

Sources: https://oeis.org/A194091 and
https://www-cs-faculty.stanford.edu/~knuth/programs/squaregraph.w.
-/

namespace OMA.S_oeis_a194091

/-- The matching on the cyclically ordered, labeled boundary points. A function records
the partner of each point, so there is no extra choice of labels for the chords. -/
def Matching (n : ℕ) :=
  {m : Fin (2 * n) → Fin (2 * n) // Function.Involutive m ∧ ∀ i, m i ≠ i}

/-- Use the smaller endpoint to name each chord. -/
def Chord {n : ℕ} (m : Matching n) := {i : Fin (2 * n) // i < m.val i}

/-- Two chords cross exactly when their endpoints strictly alternate. -/
def crossingGraph {n : ℕ} (m : Matching n) : SimpleGraph (Chord m) where
  Adj i j :=
    (i.val < j.val ∧ j.val < m.val i.val ∧ m.val i.val < m.val j.val) ∨
    (j.val < i.val ∧ i.val < m.val j.val ∧ m.val j.val < m.val i.val)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i h => h.elim (fun h => (lt_irrefl i.val) h.1)
    (fun h => (lt_irrefl i.val) h.1)⟩

/-- The gap just before label `j` lies on the chord's increasing arc. -/
def onArc {n : ℕ} {m : Matching n} (i : Chord m) (j : Fin (2 * n)) : Prop :=
  i.val < j ∧ j ≤ m.val i.val

/-- Knuth's boundary condition: no region touches two gaps. In the chord disk two
gaps border the same region precisely when they are on the same side of every chord. -/
def distinctGapRegions {n : ℕ} (m : Matching n) : Prop :=
  Function.Injective (fun j : Fin (2 * n) => fun i : Chord m => onArc i j)

/-- Knuth counts labeled chord diagrams, so neither rotations nor reflections are
quotiented out. The series starts at perimeter two, following the OEIS offset. -/
noncomputable def squaregraphs (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    Nat.card {m : Matching n // (crossingGraph m).CliqueFree 3 ∧ distinctGapRegions m}

noncomputable def connectedMatchings (n : ℕ) : ℕ :=
  Nat.card {m : Matching n // (crossingGraph m).CliqueFree 3 ∧ (crossingGraph m).Connected}

noncomputable def A : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (squaregraphs n : ℤ))

/-- The ordinary generating function of A005700. -/
def T : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (catalan n : ℤ) * catalan (n + 2) - (catalan (n + 1) : ℤ)^2)

/-- The proposed next eight terms, matching interpretation, and generating function
identity. OEIS credits Scherer (2021), equation (4.30), for the last identity. -/
theorem main :
    List.ofFn (fun i : Fin 8 => squaregraphs (11 + i.val)) =
      [23031395, 218862682, 2134993642, 21301755122, 216752986922,
        2243977451994, 23590001630055, 251411579942151] ∧
    (∀ n : ℕ, 1 ≤ n → squaregraphs n = connectedMatchings n) ∧
    A.subst (PowerSeries.X * T ^ 2) = T - 1 := by
  sorry

end OMA.S_oeis_a194091
