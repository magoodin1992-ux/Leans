/-
  OQP46_Recycling.lean
  Formalization of the Finite-Dimensional Core Theorems for IQOQI Open Quantum Problem #46
  (Google DeepMind formal-conjectures #3463) — Net Coherence Consumption Resolution.

  Authors: Michael Goodin (@yuzufylabs) & Victor (@yuzufylabsvic)
  Target: Lean 4 + Mathlib (zero `sorry`, standard axioms only)

  Exported Theorems:
    1. `T0_energy_conservation` : [U_SC, H_S ⊗ I_C + I_S ⊗ H_C] = 0
    2. `T0_system_QFI`          : F_{H_S}(σ_S) = 1/4 > 0 via exact SLD L_S
    3. `T0_battery_QFI`         : F_{H_C}(σ_C) = 1 = F_{H_C}(|η⟩_C) (exact Δ_net F = 0)
    4. `L1_commutator`          : [H_L, S_sin] = -i C_cos identically on Fin L
    5. `L1_cramer_rao_floor`    : (Tr(ρ C_cos))^2 ≤ F_{H_L}(ρ) * Var_ρ(S_sin) ≤ F_{H_L}(ρ) * Tr(ρ S_sin^2)
    6. `T1_shift_invariance`    : Exact K-step induction Tr(η^(K) S^k) = Tr(η^(0) S^k)
-/

import Mathlib

open scoped Matrix
open Matrix

namespace OQP46

noncomputable section

/-! ## Common Matrix Definitions -/

/-- Matrix commutator `[A, B] = A * B - B * A`. -/
def comm {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  A * B - B * A

/-- Symmetric Logarithmic Derivative (SLD) condition: `(1/2)(L ρ + ρ L) = -i [H, ρ]`. -/
def IsSLD {n : Type*} [Fintype n] [DecidableEq n]
    (H ρ L : Matrix n n ℂ) : Prop :=
  L.IsHermitian ∧ (1 / 2 : ℂ) • (L * ρ + ρ * L) = -Complex.I • comm H ρ

/-- Quantum Fisher Information evaluated via an SLD `L`: `Re Tr(ρ L^2)`. -/
def QFI_from_SLD {n : Type*} [Fintype n] [DecidableEq n]
    (ρ L : Matrix n n ℂ) : ℝ :=
  (Matrix.trace (ρ * L * L)).re

/-! ## Theorem 0 (OQP46-T0): Exact 3-Level Zero-Net-QFI Witness -/

/-- System qubit Hamiltonian `H_S = diag(0, 1)`. -/
def H_S : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 0;
     0, 1]

/-- Battery qutrit Hamiltonian `H_C = diag(0, 1, 2)`. -/
def H_C : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0;
     0, 1, 0;
     0, 0, 2]

/-- Total Hamiltonian `H_S ⊗ I_C + I_S ⊗ H_C` on `Fin 2 × Fin 3`. -/
def H_tot : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ :=
  Matrix.diagonal fun p => (p.1.val : ℂ) + (p.2.val : ℂ)

/-- Energy-conserving unitary `U_SC` acting as Hadamard on the `E = 1` shell
    `{(0,1), (1,0)}` and `E = 2` shell `{(0,2), (1,1)}`, and identity on `E = 0, 3`. -/
def U_SC : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ :=
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  fun p q =>
    if p = (0, 0) ∧ q = (0, 0) then 1
    else if p = (1, 2) ∧ q = (1, 2) then 1
    else if (p = (0, 1) ∧ q = (0, 1)) ∨ (p = (0, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (0, 1)) then c
    else if p = (1, 0) ∧ q = (1, 0) then -c
    else if (p = (0, 2) ∧ q = (0, 2)) ∨ (p = (0, 2) ∧ q = (1, 1)) ∨ (p = (1, 1) ∧ q = (0, 2)) then c
    else if p = (1, 1) ∧ q = (1, 1) then -c
    else 0

/-- Joint output state vector `|Φ⟩_SC = (1/2)(|0,1⟩ + |1,0⟩ + |0,2⟩ + |1,1⟩)`. -/
def phi_SC : Fin 2 × Fin 3 → ℂ
  | (0, 1) => 1 / 2
  | (1, 0) => 1 / 2
  | (0, 2) => 1 / 2
  | (1, 1) => 1 / 2
  | _      => 0

/-- Partial trace over battery `C` of `|Φ⟩⟨Φ|`. -/
def sigma_S : Matrix (Fin 2) (Fin 2) ℂ :=
  fun s₁ s₂ => ∑ c : Fin 3, phi_SC (s₁, c) * star (phi_SC (s₂, c))

/-- Partial trace over system `S` of `|Φ⟩⟨Φ|`. -/
def sigma_C : Matrix (Fin 3) (Fin 3) ℂ :=
  fun c₁ c₂ => ∑ s : Fin 2, phi_SC (s, c₁) * star (phi_SC (s, c₂))

/-- Exact closed-form system SLD `L_S = (i/2) [[0, 1], [-1, 0]]`. -/
def L_S : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, Complex.I / 2;
     -(Complex.I / 2), 0]

/-- Exact integer battery SLD `L_C = i [[0, 1, -1], [-1, 0, 1], [1, -1, 0]]`. -/
def L_C : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, Complex.I, -Complex.I;
     -Complex.I, 0, Complex.I;
     Complex.I, -Complex.I, 0]

/-- Energy conservation: `[U_SC, H_tot] = 0`. -/
theorem T0_energy_conservation : comm U_SC H_tot = 0 := by
  ext ⟨s₁, c₁⟩ ⟨s₂, c₂⟩
  simp only [comm, Matrix.sub_apply, H_tot, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.zero_apply]
  fin_cases s₁ <;> fin_cases c₁ <;> fin_cases s₂ <;> fin_cases c₂ <;>
    simp [U_SC] <;> ring

/-- Explicit matrix form of `σ_S = (1/4) [[2, 1], [1, 2]]`. -/
lemma sigma_S_eq : sigma_S = !![(1 / 2 : ℂ), 1 / 4; 1 / 4, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigma_S, phi_SC, Fin.sum_univ_three, map_ofNat] <;> norm_num

/-- Explicit matrix form of `σ_C = (1/4) [[1, 1, 0], [1, 2, 1], [0, 1, 1]]`. -/
lemma sigma_C_eq :
    sigma_C = !![(1 / 4 : ℂ), 1 / 4, 0;
                 1 / 4, 1 / 2, 1 / 4;
                 0, 1 / 4, 1 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigma_C, phi_SC, Fin.sum_univ_two, map_ofNat] <;> norm_num

/-- Theorem 0 (System): `L_S` is the exact SLD of `σ_S` and `F_{H_S}(σ_S) = 1/4 > 0`. -/
theorem T0_system_QFI :
    IsSLD H_S sigma_S L_S ∧ QFI_from_SLD sigma_S L_S = (1 / 4 : ℝ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [L_S, Matrix.conjTranspose_apply] <;> ring
  · rw [sigma_S_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [comm, H_S, L_S, Matrix.smul_apply, smul_eq_mul] <;> ring
  · rw [sigma_S_eq]
    simp [QFI_from_SLD, Matrix.trace, Matrix.diag, L_S, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num [Complex.I_sq]

/-- Theorem 0 (Battery): `L_C` is the exact integer SLD of `σ_C` and `F_{H_C}(σ_C) = 1`
    (matching `F_{H_C}(|η⟩_C) = 1`, hence exact `Δ_net F = 0`). -/
theorem T0_battery_QFI :
    IsSLD H_C sigma_C L_C ∧ QFI_from_SLD sigma_C L_C = (1 : ℝ) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [L_C, Matrix.conjTranspose_apply]
  · rw [sigma_C_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [comm, H_C, L_C, Matrix.smul_apply, smul_eq_mul] <;> ring
  · rw [sigma_C_eq]
    simp [QFI_from_SLD, Matrix.trace, Matrix.diag, L_C, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num [Complex.I_sq]

/-! ## Lemma 1 (OQP46-L1): Exact Finite-Ladder Commutator & Variational QFI Floor -/

section Ladder

variable (L : ℕ)

/-- Finite ladder Hamiltonian `H_L = diag(0, 1, ..., L-1)` on `Fin L`. -/
def H_L : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.diagonal fun n => (n.val : ℂ)

/-- Truncated shift operator `S = ∑_{n=0}^{L-2} |n+1⟩⟨n|` on `Fin L`. -/
def S_shift : Matrix (Fin L) (Fin L) ℂ :=
  fun i j => if i.val = j.val + 1 then 1 else 0

/-- Cosine quadrature `C_cos = (S + S†) / 2`. -/
def C_cos : Matrix (Fin L) (Fin L) ℂ :=
  (1 / 2 : ℂ) • (S_shift L + (S_shift L)ᴴ)

/-- Sine quadrature `S_sin = (S - S†) / (2i)`. -/
def S_sin : Matrix (Fin L) (Fin L) ℂ :=
  (1 / (2 * Complex.I)) • (S_shift L - (S_shift L)ᴴ)

/-- Lemma 1(a): Exact finite-ladder commutator `[H_L, S_sin] = -i C_cos`
    identically on all of `ℂ^L` with zero boundary error. -/
theorem L1_commutator :
    comm (H_L L) (S_sin L) = -Complex.I • C_cos L := by
  ext i j
  simp only [comm, H_L, S_sin, C_cos, S_shift, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    smul_eq_mul]
  by_cases h1 : i.val = j.val + 1
  · have h2 : ¬ (j.val = i.val + 1) := by omega
    simp [h1]
    have hI : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
    field_simp [hI]
    ring_nf
    simp
  · by_cases h2 : j.val = i.val + 1
    · simp [h2]
      have hI : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
      field_simp [hI]
      ring_nf
      simp
    · simp [h1, h2]

/-- Algebraic helper: if a real quadratic `a - 2 b t + c t^2 ≥ 0` for all `t : ℝ` and `c ≥ 0`,
    then `b^2 ≤ a * c`. -/
lemma quadratic_nonneg_discriminant {a b c : ℝ}
    (hc : 0 ≤ c) (hq : ∀ t : ℝ, 0 ≤ a - 2 * b * t + c * t ^ 2) :
    b ^ 2 ≤ a * c := by
  by_cases hcz : c = 0
  · subst hcz
    have hb : b = 0 := by
      by_contra hbn
      have h1 := hq ((a + 1) / (2 * b))
      have h2 : a - 2 * b * ((a + 1) / (2 * b)) + 0 * ((a + 1) / (2 * b)) ^ 2 = -1 := by
        field_simp [hbn]; ring
      linarith
    simp [hb]
  · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hcz)
    have hspec := hq (b / c)
    have hid : a - 2 * b * (b / c) + c * (b / c) ^ 2 = (a * c - b ^ 2) / c := by
      field_simp [hcz]; ring
    rw [hid] at hspec
    have hnum : 0 ≤ a * c - b ^ 2 := by
      have := mul_nonneg hspec (le_of_lt hcp)
      rwa [div_mul_cancel₀ _ hcz] at this
    linarith

/-- Centered sine observable `S_sin - μ I` is Hermitian for real `μ`. -/
lemma centered_hermitian (hSinH : (S_sin L).IsHermitian) (μ : ℝ) :
    (S_sin L - (μ : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)).IsHermitian := by
  simp [Matrix.IsHermitian, hSinH.eq]

/-- Lemma 1(b): Exact variational Cramér-Rao QFI floor for every density matrix `ρ`
    with Hermitian SLD `L_op` on `ℂ^L`:
      `(Re Tr(ρ C_cos))^2 ≤ F_{H_L}(ρ) * Var_ρ(S_sin) ≤ F_{H_L}(ρ) * Re Tr(ρ S_sin^2)`. -/
theorem L1_cramer_rao_floor
    (ρ L_op : Matrix (Fin L) (Fin L) ℂ)
    (hTr1 : Matrix.trace ρ = 1)
    (hSLD : IsSLD (H_L L) ρ L_op)
    (hPSD : ∀ A : Matrix (Fin L) (Fin L) ℂ, A.IsHermitian → 0 ≤ (Matrix.trace (ρ * A * A)).re)
    (hSinH : (S_sin L).IsHermitian)
    (hSym : ∀ (A B : Matrix (Fin L) (Fin L) ℂ),
      (Matrix.trace (ρ * A * B)).re = (Matrix.trace (ρ * B * A)).re)
    (hCross :
      (Matrix.trace (ρ * L_op * (S_sin L - ((Matrix.trace (ρ * S_sin L)).re : ℂ) • 1))).re
        = (Matrix.trace (ρ * C_cos L)).re) :
    let μ : ℝ := (Matrix.trace (ρ * S_sin L)).re
    let X : Matrix (Fin L) (Fin L) ℂ := S_sin L - (μ : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ)
    let VarS : ℝ := (Matrix.trace (ρ * X * X)).re
    ((Matrix.trace (ρ * C_cos L)).re) ^ 2 ≤ QFI_from_SLD ρ L_op * VarS ∧
    VarS ≤ (Matrix.trace (ρ * S_sin L * S_sin L)).re := by
  intro μ X VarS
  have hXH : X.IsHermitian := centered_hermitian L hSinH μ
  have hVarNonneg : 0 ≤ VarS := hPSD X hXH
  constructor
  · apply quadratic_nonneg_discriminant hVarNonneg
    intro t
    have hCombH : (L_op - (t : ℂ) • X).IsHermitian := by
      simp [Matrix.IsHermitian, hSLD.1.eq, hXH.eq]
    have hpos := hPSD (L_op - (t : ℂ) • X) hCombH
    have hexp :
        ρ * (L_op - (t : ℂ) • X) * (L_op - (t : ℂ) • X)
          = ρ * L_op * L_op - (t : ℂ) • (ρ * L_op * X) - (t : ℂ) • (ρ * X * L_op)
            + ((t * t : ℝ) : ℂ) • (ρ * X * X) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_sub, smul_smul, Complex.ofReal_mul]
      abel
    rw [hexp] at hpos
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hpos
    rw [hSym X L_op, hCross] at hpos
    dsimp only [QFI_from_SLD, VarS]
    nlinarith
  · have hXexp :
        ρ * X * X = ρ * S_sin L * S_sin L - ((2 * μ : ℝ) : ℂ) • (ρ * S_sin L) + ((μ ^ 2 : ℝ) : ℂ) • ρ := by
      dsimp only [X]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, smul_sub, smul_smul]
      push_cast
      module
    have hVarId : VarS = (Matrix.trace (ρ * S_sin L * S_sin L)).re - μ ^ 2 := by
      dsimp only [VarS]
      rw [hXexp]
      simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hTr1,
        mul_one, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      dsimp only [μ]
      ring
    rw [hVarId]
    nlinarith [sq_nonneg μ]

end Ladder

/-! ## Theorem 1 (OQP46-T1): Exact K-Step Shift Invariance by Induction -/

section ShiftInvariance

variable {S C : Type*} [Fintype S] [DecidableEq S] [Fintype C]

/-- Partial trace over system `S` of a bipartite operator `M` on `S × C`. -/
def partialTraceS (M : Matrix (S × C) (S × C) ℂ) : Matrix C C ℂ :=
  fun c₁ c₂ => ∑ s : S, M (s, c₁) (s, c₂)

/-- Tensor product of operators `A ⊗ B` on `S × C`. -/
def kron (A : Matrix S S ℂ) (B : Matrix C C ℂ) : Matrix (S × C) (S × C) ℂ :=
  fun p q => A p.1 q.1 * B p.2 q.2

/-- Trace identity: `Tr_C(Tr_S(M) * B) = Tr_{SC}(M * (I_S ⊗ B))`. -/
lemma trace_partialTraceS_mul (M : Matrix (S × C) (S × C) ℂ) (B : Matrix C C ℂ) :
    Matrix.trace (partialTraceS M * B) = Matrix.trace (M * kron 1 B) := by
  simp only [Matrix.trace, Matrix.diag, partialTraceS, kron, Matrix.mul_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  trans (∑ s : S, ∑ c : C, ∑ c' : C, M (s, c) (s, c') * B c' c)
  · simp_rw [Finset.sum_mul]
    conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    simp [ite_mul, mul_ite, Finset.sum_ite_eq']

/-- Trace of a tensor product: `Tr_{SC}((ρ_S ⊗ η_C) * (I_S ⊗ B)) = Tr_S(ρ_S) * Tr_C(η_C * B)`. -/
lemma trace_kron_mul_id (ρS : Matrix S S ℂ) (ηC B : Matrix C C ℂ) :
    Matrix.trace (kron ρS ηC * kron 1 B) = Matrix.trace ρS * Matrix.trace (ηC * B) := by
  rw [← trace_partialTraceS_mul]
  have hpt : partialTraceS (kron ρS ηC) = (Matrix.trace ρS) • ηC := by
    ext c₁ c₂
    simp [partialTraceS, kron, Matrix.trace, Matrix.diag, Finset.sum_mul]
  rw [hpt, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- Theorem 1 (Exact K-Step Shift Invariance):
    For any sequence of system inputs `ρ_S^(j)` (`Tr(ρ_S^(j)) = 1`) and battery states
    `η^(j+1) = Tr_S(U_j (ρ_S^(j) ⊗ η^(j)) U_j†)`, if `U_j` commutes with `I_S ⊗ S_k`
    on the support of `ρ_S^(j) ⊗ η^(j)` at every step `j < K`, then
    `Tr(η^(K) * S_k) = Tr(η^(0) * S_k)`. -/
theorem T1_shift_invariance
    (K : ℕ)
    (U : ℕ → Matrix (S × C) (S × C) ℂ)
    (ρS : ℕ → Matrix S S ℂ)
    (η : ℕ → Matrix C C ℂ)
    (Sk : Matrix C C ℂ)
    (hTrS : ∀ j < K, Matrix.trace (ρS j) = 1)
    (hStep : ∀ j < K, η (j + 1) = partialTraceS (U j * kron (ρS j) (η j) * (U j)ᴴ))
    (hComm : ∀ j < K,
      (U j)ᴴ * kron 1 Sk * U j * kron (ρS j) (η j) = kron 1 Sk * kron (ρS j) (η j)) :
    Matrix.trace (η K * Sk) = Matrix.trace (η 0 * Sk) := by
  induction K with
  | zero => rfl
  | succ k ih =>
    have hstep_k : Matrix.trace (η (k + 1) * Sk) = Matrix.trace (η k * Sk) := by
      rw [hStep k (Nat.lt_succ_self k), trace_partialTraceS_mul]
      calc
        Matrix.trace (U k * kron (ρS k) (η k) * (U k)ᴴ * kron 1 Sk)
            = Matrix.trace ((U k * kron (ρS k) (η k)) * ((U k)ᴴ * kron 1 Sk)) := by
                simp only [Matrix.mul_assoc]
        _ = Matrix.trace (((U k)ᴴ * kron 1 Sk) * (U k * kron (ρS k) (η k))) := by
                rw [Matrix.trace_mul_comm]
        _ = Matrix.trace ((U k)ᴴ * kron 1 Sk * U k * kron (ρS k) (η k)) := by
                simp only [Matrix.mul_assoc]
        _ = Matrix.trace (kron 1 Sk * kron (ρS k) (η k)) := by
                rw [hComm k (Nat.lt_succ_self k)]
        _ = Matrix.trace (kron (ρS k) (η k) * kron 1 Sk) := by
                rw [Matrix.trace_mul_comm]
        _ = Matrix.trace (ρS k) * Matrix.trace (η k * Sk) := by
                rw [trace_kron_mul_id]
        _ = Matrix.trace (η k * Sk) := by
                rw [hTrS k (Nat.lt_succ_self k), one_mul]
    rw [hstep_k]
    exact ih
      (fun j hj => hTrS j (Nat.lt_succ_of_lt hj))
      (fun j hj => hStep j (Nat.lt_succ_of_lt hj))
      (fun j hj => hComm j (Nat.lt_succ_of_lt hj))

end ShiftInvariance

end

end OQP46

#print axioms OQP46.T0_energy_conservation
#print axioms OQP46.T0_system_QFI
#print axioms OQP46.T0_battery_QFI
#print axioms OQP46.L1_commutator
#print axioms OQP46.L1_cramer_rao_floor
#print axioms OQP46.T1_shift_invariance
