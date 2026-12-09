module

public import Lib.HilbertModularForms.Silliman.ThetaGeneric.DataAdelic

/-!
# Global Unimodular Lattice `L_t` for `ThetaLatticeData`

* `MS D S`: integral vectors in `𝓞_F^{m+m}` whose mod-`v` reduction for `v ∈ S` lies in the first
  `m` columns of `D.U_res v`;
* `L_unimodular D t = splitA t • MS D (splitS t)`;
* `σ_mem_MS` and `σ_mem_L_unimodular`: invariance of `MS D S` and `L_unimodular D t` under `D.σ`,
  proved directly from the block-diagonality `D.hσ_block`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField
open scoped Matrix nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (resMap resMap_algebraMap evalRes
  evalRes_algebraMap mem_completedIdeal_iff_evalRes_eq_zero exists_square_mul_squarefree
  splitA splitS splitBIdeal splitB split_eq)

section GlobalLattice

variable {F : Type} [Field F] [NumberField F]

/-- Embed an integral vector `Fin n → 𝓞 F` into `Fin n → F`. -/
def embedIntVec {n : ℕ} (x : Fin n → 𝓞 F) : Fin n → F :=
  fun i ↦ algebraMap (𝓞 F) F (x i)

/-- Integral vectors in `𝓞_F^{m+m}` whose mod-`v` reduction for `v ∈ S` lies in the first
`m` columns of `D.U_res v`. -/
def MS {m p : ℕ} (D : ThetaLatticeData m p F) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Submodule (𝓞 F) (Fin (m + m) → F) where
  carrier := { y : Fin (m + m) → F | ∃ x : Fin (m + m) → 𝓞 F, embedIntVec x = y ∧
    ∀ v ∈ S, ∃ u : Fin m → (𝓞 F ⧸ v.asIdeal),
      (fun i ↦ Ideal.Quotient.mk v.asIdeal (x i)) =
        (D.U_res v : Matrix (Fin (m + m)) (Fin (m + m)) (𝓞 F ⧸ v.asIdeal)).mulVec
          (Fin.append u 0) }
  add_mem' := by
    rintro _ _ ⟨x₁, rfl, h₁⟩ ⟨x₂, rfl, h₂⟩
    refine ⟨x₁ + x₂, funext fun i ↦ map_add _ _ _, fun v hv ↦ ?_⟩
    obtain ⟨u₁, hu₁⟩ := h₁ v hv
    obtain ⟨u₂, hu₂⟩ := h₂ v hv
    refine ⟨u₁ + u₂, funext fun i ↦ ?_⟩
    simp only [Pi.add_apply, map_add, congrFun hu₁ i, congrFun hu₂ i]
    rw [← Pi.add_apply, ← Matrix.mulVec_add]
    congr 2; ext j
    refine Fin.addCases (fun k ↦ by simp only [Pi.add_apply, Fin.append_left])
      (fun k ↦ by simp only [Pi.add_apply, Fin.append_right, Pi.zero_apply, add_zero]) j
  zero_mem' := ⟨0, funext fun _ ↦ map_zero _, fun v _ ↦ ⟨0, funext fun i ↦ by
    have h0 : Fin.append (0 : Fin m → 𝓞 F ⧸ v.asIdeal) (0 : Fin m → 𝓞 F ⧸ v.asIdeal) = 0 :=
      funext <| Fin.addCases (fun k ↦ Fin.append_left _ _ k) (fun k ↦ Fin.append_right _ _ k)
    simp [h0]⟩⟩
  smul_mem' := by
    rintro c _ ⟨x, rfl, hx⟩
    refine ⟨c • x, funext fun i ↦ by simp [embedIntVec, Algebra.smul_def], fun v hv ↦ ?_⟩
    obtain ⟨u, hu⟩ := hx v hv
    refine ⟨(Ideal.Quotient.mk v.asIdeal c) • u, funext fun i ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, congrFun hu i]
    rw [← smul_eq_mul, ← Pi.smul_apply, ← Matrix.mulVec_smul]
    congr 2; ext j
    refine Fin.addCases (fun k ↦ by simp only [Pi.smul_apply, smul_eq_mul, Fin.append_left])
      (fun k ↦ by simp only [Pi.smul_apply, smul_eq_mul, Fin.append_right, Pi.zero_apply, mul_zero]) j

/-- Scalar product `I • M` of a fractional ideal `I` and an `𝓞_F`-submodule `M ⊂ F^n`. -/
def idealSmulSubmodule {n : ℕ} (I : FractionalIdeal (𝓞 F)⁰ F)
    (M : Submodule (𝓞 F) (Fin n → F)) :
    Submodule (𝓞 F) (Fin n → F) :=
  Submodule.span (𝓞 F) { z : Fin n → F | ∃ c ∈ I, ∃ m ∈ M, c • m = z }

omit [NumberField F] in
theorem mem_idealSmulSubmodule_of_mem {n : ℕ} {I : FractionalIdeal (𝓞 F)⁰ F}
    {M : Submodule (𝓞 F) (Fin n → F)} {c : F} (hc : c ∈ I) {x : Fin n → F} (hx : x ∈ M) :
    c • x ∈ idealSmulSubmodule I M :=
  Submodule.subset_span ⟨c, hc, x, hx, rfl⟩

/-- Global unimodular lattice `L_t` over `t` for `D : ThetaLatticeData m p F`. -/
def L_unimodular {m p : ℕ} (D : ThetaLatticeData m p F) (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Submodule (𝓞 F) (Fin (m + m) → F) :=
  idealSmulSubmodule (splitA t : FractionalIdeal (𝓞 F)⁰ F) (MS D (splitS t))

/-- `D.σ` preserves `MS D S` (from block-diagonality of `U_v⁻¹ σ U_v`). -/
theorem σ_mem_MS {m p : ℕ} (D : ThetaLatticeData m p F) (S : Finset (HeightOneSpectrum (𝓞 F)))
    {y : Fin (m + m) → F} (hy : y ∈ MS D S) :
    (D.σ.map (Int.castRingHom F)).mulVec y ∈ MS D S := by
  obtain ⟨x, rfl, hx⟩ := hy
  refine ⟨(D.σ.map (Int.castRingHom (𝓞 F))).mulVec x, ?_, fun v hv ↦ ?_⟩
  · funext i
    simp [embedIntVec, Matrix.mulVec, dotProduct, map_sum, map_mul, map_intCast]
  · obtain ⟨u, hu⟩ := hx v hv
    let k := 𝓞 F ⧸ v.asIdeal
    let σ_res : Matrix (Fin (m + m)) (Fin (m + m)) k :=
      (D.U_res v)⁻¹.val * D.σ.map (Int.castRingHom k) * (D.U_res v).val
    have hinv : (D.U_res v)⁻¹.val = ((D.U_local v)⁻¹).val.map (resMap v) := by
      have h : (D.U_res v)⁻¹ = Matrix.GeneralLinearGroup.map (resMap v) (D.U_local v)⁻¹ :=
        (map_inv _ _).symm
      rw [h]; rfl
    have hσ_map : σ_res =
        (((D.U_local v)⁻¹ : GL (Fin (m + m)) (v.adicCompletionIntegers F)).val *
          D.σ.map (Int.castRingHom (v.adicCompletionIntegers F)) * (D.U_local v).val).map
          (resMap v) := by
      simp only [σ_res, Matrix.map_mul, hinv]
      congr 2; ext i j; simp
    have hblock : ∀ i j : Fin m, σ_res (Fin.natAdd m i) (Fin.castAdd m j) = 0 := fun i j ↦ by
      rw [hσ_map, Matrix.map_apply, (D.hσ_block v i j).2, map_zero]
    let w : Fin (m + m) → k := σ_res.mulVec (Fin.append u 0)
    refine ⟨fun i ↦ w (Fin.castAdd m i), ?_⟩
    have hw_eq : Fin.append (fun i ↦ w (Fin.castAdd m i)) 0 = w := by
      refine funext <| Fin.addCases (fun i ↦ by simp) (fun i ↦ ?_)
      simp only [Fin.append_right, Pi.zero_apply, w, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
        hblock, zero_mul, Finset.sum_const_zero, Fin.append_left, mul_zero, add_zero]
    rw [hw_eq]
    have hmk : (fun i ↦ Ideal.Quotient.mk v.asIdeal
        ((D.σ.map (Int.castRingHom (𝓞 F))).mulVec x i)) =
        (D.σ.map (Int.castRingHom k)).mulVec (fun i ↦ Ideal.Quotient.mk v.asIdeal (x i)) := by
      funext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul, map_intCast]
    rw [hmk, hu, Matrix.mulVec_mulVec, show (D.U_res v).val.mulVec w =
        ((D.U_res v).val * σ_res).mulVec (Fin.append u 0) from Matrix.mulVec_mulVec _ _ _]
    congr 1
    simp only [σ_res, ← Matrix.mul_assoc, (D.U_res v).mul_inv, Matrix.one_mul]

/-- `D.σ` preserves `L_unimodular D t`. -/
theorem σ_mem_L_unimodular {m p : ℕ} (D : ThetaLatticeData m p F)
    (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {y : Fin (m + m) → F} (hy : y ∈ L_unimodular D t) :
    (D.σ.map (Int.castRingHom F)).mulVec y ∈ L_unimodular D t := by
  induction hy using Submodule.span_induction with
  | mem _ hw =>
    rcases hw with ⟨c, hc, x, hx, rfl⟩
    rw [Matrix.mulVec_smul]
    exact mem_idealSmulSubmodule_of_mem hc (σ_mem_MS D _ hx)
  | zero => rw [Matrix.mulVec_zero]; exact (L_unimodular D t).zero_mem
  | add y₁ y₂ _ _ hy₁ hy₂ => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hy₁ hy₂
  | smul r y _ hy =>
    rw [show r • y = (algebraMap (𝓞 F) F r) • y from rfl, Matrix.mulVec_smul]
    exact (L_unimodular D t).smul_mem r hy

end GlobalLattice

end Lib.HilbertModularForms.Silliman.ThetaGeneric
