import Mathlib

def ekTightAbelianHost {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ (N : ℕ) (group : AddCommGroup (Fin N)), by
    letI : AddCommGroup (Fin N) := group
    exact
      ∃ (S : Set (Fin N)) (embed : Fin n ↪ Fin N),
        let d := Nat.card ↥S
        n < N ∧
        0 ∉ S ∧
        (∀ s, s ∈ S ↔ -s ∈ S) ∧
        (∀ u v, G.Adj u v ↔ embed u - embed v ∈ S) ∧
        (N - n) * d = n * (d - k)

def ekVertexVector (n N : ℕ) (v : Fin n) : Fin n → ZMod N :=
  fun x => if x = v then 1 else 0

def ekDifference {n N : ℕ} (L : AddSubgroup (Fin n → ZMod N))
    (u v : Fin n) : (Fin n → ZMod N) ⧸ L :=
  QuotientAddGroup.mk' L (ekVertexVector n N u - ekVertexVector n N v)

def ekEdgeClasses {n N : ℕ} (G : SimpleGraph (Fin n))
    (L : AddSubgroup (Fin n → ZMod N)) : Set ((Fin n → ZMod N) ⧸ L) :=
  {q | ∃ u v : Fin n, G.Adj u v ∧ ekDifference L u v = q}

def ekQuotientCriterion {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ (N d : ℕ) (L : AddSubgroup (Fin n → ZMod N)),
    n < N ∧ N < 2 * n ∧ k < d ∧ d ≤ n ∧
    (N - n) * d = n * (d - k) ∧
    Nat.card ((Fin n → ZMod N) ⧸ L) = N ∧
    (∀ u v : Fin n, u ≠ v → ekDifference L u v ≠ 0) ∧
    (∀ u v : Fin n, ¬ G.Adj u v → ekDifference L u v ∉ ekEdgeClasses G L) ∧
    Nat.card ↥(ekEdgeClasses G L) = d

def wishpool_target_prop : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
    2 ≤ n →
    G.Connected →
    (∀ v : Fin n, Nat.card {w : Fin n // G.Adj v w} = k) →
    (ekTightAbelianHost G k ↔ ekQuotientCriterion G k)
