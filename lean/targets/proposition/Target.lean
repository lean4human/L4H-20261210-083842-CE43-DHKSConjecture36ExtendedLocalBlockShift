import Mathlib

open scoped BigOperators Matrix

noncomputable def DHKSBlockShift.physicalJ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

noncomputable def DHKSBlockShift.qubitZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

noncomputable def DHKSBlockShift.tensorOp {n : ℕ}
    (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

noncomputable def DHKSBlockShift.J : Matrix (Fin 2) (Fin 2) ℂ := DHKSBlockShift.physicalJ2.map (algebraMap ℝ ℂ)

noncomputable def DHKSBlockShift.Pout : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,0,0,0; 0,0,1,0; 0,-1,0,0; 0,0,0,1]

noncomputable def DHKSBlockShift.PiLoc (n : ℕ) : Set (Matrix (Lex (Fin n → Fin 2)) (Lex (Fin n → Fin 2)) ℂ) :=
  {M | ∃ P, (∀ k, P k ∈ ({1, -1, DHKSBlockShift.J, -DHKSBlockShift.J} : Set _)) ∧ M = DHKSBlockShift.tensorOp P}

noncomputable def DHKSBlockShift.adjacent {n : ℕ} (k : Fin (n - 1)) : (Matrix (Lex (Fin n → Fin 2)) (Lex (Fin n → Fin 2)) ℂ) :=
  fun x y =>
  DHKSBlockShift.Pout (finProdFinEquiv (x ⟨k.val, by omega⟩, x ⟨k.val+1, by omega⟩))
    (finProdFinEquiv (y ⟨k.val, by omega⟩, y ⟨k.val+1, by omega⟩)) *
    ∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≠ k.val ∧ j.val ≠ k.val+1),
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (x j) (y j)

noncomputable def DHKSBlockShift.outGenerators (n : ℕ) : Set (Matrix (Lex (Fin n → Fin 2)) (Lex (Fin n → Fin 2)) ℂ)ˣ :=
  {u | ∃ k : Fin (n-1), (u : (Matrix (Lex (Fin n → Fin 2)) (Lex (Fin n → Fin 2)) ℂ)) = DHKSBlockShift.adjacent k}

noncomputable def DHKSBlockShift.PiOut (n : ℕ) : Subgroup (Matrix (Lex (Fin n → Fin 2)) (Lex (Fin n → Fin 2)) ℂ)ˣ := Subgroup.closure (DHKSBlockShift.outGenerators n)

noncomputable def DHKSBlockShift.PiEx (n : ℕ) : Set (Matrix (Lex (Fin n → Fin 2)) (Lex (Fin n → Fin 2)) ℂ) :=
  {M | ∃ p ∈ DHKSBlockShift.PiLoc n, ∃ q : (Matrix (Lex (Fin n → Fin 2)) (Lex (Fin n → Fin 2)) ℂ)ˣ, q ∈ DHKSBlockShift.PiOut n ∧ M = p * (q : (Matrix (Lex (Fin n → Fin 2)) (Lex (Fin n → Fin 2)) ℂ))}

noncomputable def DHKSBlockShift.tloc (n : ℕ) : Set (Matrix (Lex (Fin n → Fin 2)) (Lex (Fin n → Fin 2)) ℂ) :=
  {D | ∃ lam : Fin n → ℝ, D = ∑ k,
    DHKSBlockShift.tensorOp (fun j => if j = k then (Complex.I * (lam k : ℂ)) • DHKSBlockShift.qubitZ else 1)}

noncomputable def DHKSBlockShift.E (n : ℕ) : Set (Matrix (Lex (Fin n → Fin 2)) (Lex (Fin n → Fin 2)) ℂ) :=
  {A | ∃ D ∈ DHKSBlockShift.tloc n, ∃ φ : ℝ, φ ≠ 0 ∧ D * A - A * D = (Complex.I * (φ : ℂ)) • A}

noncomputable def DHKSBlockShift.IsBlockShift {n : ℕ} (M : (Matrix (Lex (Fin n → Fin 2)) (Lex (Fin n → Fin 2)) ℂ)) : Prop :=
  ∃ β : (Lex (Fin n → Fin 2)) → ℕ, Monotone β ∧ ∀ r c, M r c ≠ 0 → β r = β c + 1

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A ∈ DHKSBlockShift.E n, ∃ P ∈ DHKSBlockShift.PiEx n, DHKSBlockShift.IsBlockShift (P * A * P⁻¹)
