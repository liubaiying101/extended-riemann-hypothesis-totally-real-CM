module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeHecke
public import Lib.HilbertGalois.Carayol.CarayolGPrimeLocalMat
import Lib.HilbertGalois.Carayol.CarayolGPrimeCompat
import Lib.HilbertGalois.Carayol.CarayolGPrimeInvLocal
import Lib.HilbertGalois.Carayol.CarayolGPrimeSplitHecke
import Lib.HilbertGalois.Carayol.CarayolSimilGraphClosure

/-!
# Double-Coset Weight Inversion Engine for Dual `G'` Trace Transfer

Proves exact `gPrimeHeckeWeight` inversion identities (`W_{K^∨}(x) = W_K(x⁻¹)`) for:
1. Arbitrary binary kernel composition (`gPrimeHeckeWeight_comp_inv`).
2. `DecompQuotient` single-coset kernels with central shifts (`gPrimeHeckeWeight_heckeOp_inv`).
3. Split-place `S_v` and `T_v` kernels (`gPrimeHeckeWeight_splitS_inv`, `gPrimeHeckeWeight_splitT_inv`).
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField Pointwise

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section WeightInversion

open Classical in
/-- Composition of `gPrimeHeckeWeight` reverses order under inversion for arbitrary finite kernels. -/
lemma gPrimeHeckeWeight_comp_inv {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K : Subgroup (carayolSimilAdelic D d))
    {ι₁ ι₂ ι₁' ι₂' : Type*} (I₁ : Finset ι₁) (I₂ : Finset ι₂)
    (I₁' : Finset ι₁') (I₂' : Finset ι₂')
    (a₁ : ι₁ → ℂ) (a₂ : ι₂ → ℂ) (a₁' : ι₁' → ℂ) (a₂' : ι₂' → ℂ)
    (h₁ : ι₁ → carayolSimilAdelic D d) (h₂ : ι₂ → carayolSimilAdelic D d)
    (h₁' : ι₁' → carayolSimilAdelic D d) (h₂' : ι₂' → carayolSimilAdelic D d)
    (hinv₁ : ∀ x, gPrimeHeckeWeight D K I₁' a₁' h₁' x = gPrimeHeckeWeight D K I₁ a₁ h₁ x⁻¹)
    (hinv₂ : ∀ x, gPrimeHeckeWeight D K I₂' a₂' h₂' x = gPrimeHeckeWeight D K I₂ a₂ h₂ x⁻¹)
    (x : carayolSimilAdelic D d) :
    gPrimeHeckeWeight D K (I₂' ×ˢ I₁') (fun p ↦ a₂' p.1 * a₁' p.2) (fun p ↦ h₂' p.1 * h₁' p.2) x =
      gPrimeHeckeWeight D K (I₁ ×ˢ I₂) (fun p ↦ a₁ p.1 * a₂ p.2) (fun p ↦ h₁ p.1 * h₂ p.2) x⁻¹ := by
  have h1 : gPrimeHeckeWeight D K (I₂' ×ˢ I₁') (fun p ↦ a₂' p.1 * a₁' p.2)
        (fun p ↦ h₂' p.1 * h₁' p.2) x =
      ∑ j ∈ I₂', a₂' j * gPrimeHeckeWeight D K I₁' a₁' h₁' (x * h₂' j) := by
    simp only [gPrimeHeckeWeight, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc]; split_ifs <;> ring
  have h2 : (∑ j ∈ I₂', a₂' j * gPrimeHeckeWeight D K I₁ a₁ h₁ (x * h₂' j)⁻¹) =
      ∑ i ∈ I₁, a₁ i * gPrimeHeckeWeight D K I₂' a₂' h₂' (x⁻¹ * h₁ i)⁻¹ := by
    simp only [gPrimeHeckeWeight, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : (x * h₂' j)⁻¹ * h₁ i ∈ K ↔ (x⁻¹ * h₁ i)⁻¹ * h₂' j ∈ K := by
      have heq : ((x * h₂' j)⁻¹ * h₁ i)⁻¹ = (x⁻¹ * h₁ i)⁻¹ * h₂' j := by group
      rw [← heq]; exact K.inv_mem_iff.symm
    simp only [hiff]; split_ifs <;> ring
  have h3 : (∑ i ∈ I₁, a₁ i * gPrimeHeckeWeight D K I₂ a₂ h₂ (x⁻¹ * h₁ i)) =
      gPrimeHeckeWeight D K (I₁ ×ˢ I₂) (fun p ↦ a₁ p.1 * a₂ p.2) (fun p ↦ h₁ p.1 * h₂ p.2) x⁻¹ := by
    simp only [gPrimeHeckeWeight, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc]; split_ifs <;> ring
  rw [h1]
  simp_rw [hinv₁]
  rw [h2]
  simp_rw [hinv₂, inv_inv]
  exact h3

open Classical in
private lemma gPrimeHeckeWeight_decomp_eq_ite {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K' : Subgroup (carayolSimilAdelic D d))
    (a z : carayolSimilAdelic D d) (hz : ∀ y, y * z = z * y)
    [Fintype (DecompQuotient K' K' a)] (x : carayolSimilAdelic D d) :
    gPrimeHeckeWeight D K' Finset.univ (fun _ : DecompQuotient K' K' a ↦ (1 : ℂ))
        (fun u ↦ (u.out : carayolSimilAdelic D d) * (z * a)) x =
      if (x * z)⁻¹ ∈ DoubleCoset.doubleCoset a (K' : Set (carayolSimilAdelic D d)) K'
        then 1 else 0 := by
  let S := (ConjAct.toConjAct a • K').subgroupOf K'
  let y := x * z
  have hmul_u (u : K' ⧸ S) :
      x * ((u.out : carayolSimilAdelic D d) * (z * a)) =
        y * ((u.out : carayolSimilAdelic D d) * a) := by
    rw [← mul_assoc (u.out : carayolSimilAdelic D d) z a, hz u.out,
      mul_assoc z (u.out : carayolSimilAdelic D d) a, ← mul_assoc x z]
  dsimp only [gPrimeHeckeWeight]; simp_rw [hmul_u]
  have hcard : ∀ u₁ u₂ : K' ⧸ S,
      y * ((u₁.out : carayolSimilAdelic D d) * a) ∈ K' →
      y * ((u₂.out : carayolSimilAdelic D d) * a) ∈ K' → u₁ = u₂ := fun u₁ u₂ h1 h2 ↦ by
    have hK : a⁻¹ * ((u₁.out : carayolSimilAdelic D d)⁻¹ * (u₂.out : carayolSimilAdelic D d)) * a ∈ K' := by
      have heq : a⁻¹ * ((u₁.out : carayolSimilAdelic D d)⁻¹ * (u₂.out : carayolSimilAdelic D d)) * a =
          (y * ((u₁.out : carayolSimilAdelic D d) * a))⁻¹ *
            (y * ((u₂.out : carayolSimilAdelic D d) * a)) := by group
      rw [heq]; exact K'.mul_mem (K'.inv_mem h1) h2
    rw [← QuotientGroup.out_eq' u₁, ← QuotientGroup.out_eq' u₂, QuotientGroup.eq,
      Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← ConjAct.toConjAct_inv, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]
    simpa [mul_assoc] using hK
  split_ifs with hmem
  · obtain ⟨k₁, hk₁, k₂, hk₂, hy_eq⟩ := DoubleCoset.mem_doubleCoset.mp hmem
    let u₀ : K' ⧸ S := QuotientGroup.mk ⟨k₁, hk₁⟩
    have hrel : (u₀.out⁻¹ * ⟨k₁, hk₁⟩ : K') ∈ S := by rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    have hK0 : a⁻¹ * ((u₀.out : carayolSimilAdelic D d)⁻¹ * k₁) * a ∈ K' := by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
        ← ConjAct.toConjAct_inv, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv] at hrel
      simpa [mul_assoc] using hrel
    have hu0 : y * ((u₀.out : carayolSimilAdelic D d) * a) ∈ K' := by
      have hy_inv : y = (k₁ * a * k₂)⁻¹ := inv_eq_iff_eq_inv.mp hy_eq
      rw [hy_inv, show (k₁ * a * k₂)⁻¹ * ((u₀.out : carayolSimilAdelic D d) * a) =
          k₂⁻¹ * (a⁻¹ * ((u₀.out : carayolSimilAdelic D d)⁻¹ * k₁) * a)⁻¹ by group]
      exact K'.mul_mem (K'.inv_mem hk₂) (K'.inv_mem hK0)
    rw [Finset.sum_eq_single u₀ (fun u _ hne ↦ ite_eq_right_iff.mpr fun hu ↦ False.elim (hne (hcard u u₀ hu hu0)))
      (fun h ↦ False.elim (h (Finset.mem_univ _))), ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hu0)]
  · refine Finset.sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr fun hu ↦ False.elim <| hmem ?_
    exact DoubleCoset.mem_doubleCoset.mpr ⟨u.out, u.out.2, (y * (u.out * a))⁻¹, K'.inv_mem hu,
      by rw [show y = x * z from rfl]; group⟩

open Classical in
/-- Double-coset inversion on `DecompQuotient`: `W_{v.out * z⁻¹ * g⁻¹}(x) = W_{u.out * z * g}(x⁻¹)`. -/
lemma gPrimeHeckeWeight_heckeOp_inv {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K' : Subgroup (carayolSimilAdelic D d))
    (g z : carayolSimilAdelic D d) (hz : ∀ y, y * z = z * y)
    [Fintype (DecompQuotient K' K' g)] [Fintype (DecompQuotient K' K' g⁻¹)]
    (x : carayolSimilAdelic D d) :
    gPrimeHeckeWeight D K' Finset.univ (fun _ : DecompQuotient K' K' g⁻¹ ↦ (1 : ℂ))
        (fun v ↦ (v.out : carayolSimilAdelic D d) * (z⁻¹ * g⁻¹)) x =
      gPrimeHeckeWeight D K' Finset.univ (fun _ : DecompQuotient K' K' g ↦ (1 : ℂ))
        (fun u ↦ (u.out : carayolSimilAdelic D d) * (z * g)) x⁻¹ := by
  have hz_inv (y : carayolSimilAdelic D d) : y * z⁻¹ = z⁻¹ * y :=
    mul_inv_eq_iff_eq_mul.mpr (by rw [mul_assoc, hz y, ← mul_assoc, inv_mul_cancel, one_mul])
  rw [gPrimeHeckeWeight_decomp_eq_ite K' g⁻¹ z⁻¹ hz_inv x,
    gPrimeHeckeWeight_decomp_eq_ite K' g z hz x⁻¹]
  have hiff : (x * z⁻¹)⁻¹ ∈ DoubleCoset.doubleCoset g⁻¹ (K' : Set (carayolSimilAdelic D d)) K' ↔
      (x⁻¹ * z)⁻¹ ∈ DoubleCoset.doubleCoset g (K' : Set (carayolSimilAdelic D d)) K' := by
    have hinv_eq : ((x * z⁻¹)⁻¹)⁻¹ = (x⁻¹ * z)⁻¹ := by
      rw [inv_inv, _root_.mul_inv_rev, inv_inv]
      exact mul_inv_eq_iff_eq_mul.mpr (by rw [mul_assoc, hz, ← mul_assoc, inv_mul_cancel, one_mul])
    simp only [DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨k₁, hk₁, k₂, hk₂, h⟩
      refine ⟨k₂⁻¹, K'.inv_mem hk₂, k₁⁻¹, K'.inv_mem hk₁, ?_⟩
      rw [← hinv_eq, h, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]; group
    · rintro ⟨k₁, hk₁, k₂, hk₂, h⟩
      refine ⟨k₂⁻¹, K'.inv_mem hk₂, k₁⁻¹, K'.inv_mem hk₁, ?_⟩
      have h' := congrArg (·⁻¹) h
      rw [← hinv_eq, inv_inv] at h'
      rw [h', _root_.mul_inv_rev, _root_.mul_inv_rev]; group
  simp only [hiff]

open Classical in
/-- Central/split `S_v` weight inversion: `W_{z⁻¹ * h_S⁻¹}(x) = W_{z * h_S}(x⁻¹)`. -/
lemma gPrimeHeckeWeight_splitS_inv {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (K' : Subgroup (carayolSimilAdelic D d))
    (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (z : carayolSimilAdelic D d) (hz : ∀ y, y * z = z * y)
    (x : carayolSimilAdelic D d) :
    gPrimeHeckeWeight D K' ({()} : Finset Unit) (fun _ ↦ (1 : ℂ))
        (fun _ ↦ z⁻¹ * (carayolSimilS w hstar φ_v)⁻¹) x =
      gPrimeHeckeWeight D K' ({()} : Finset Unit) (fun _ ↦ (1 : ℂ))
        (fun _ ↦ z * carayolSimilS w hstar φ_v) x⁻¹ := by
  have hiff : x * (z⁻¹ * (carayolSimilS w hstar φ_v)⁻¹) ∈ K' ↔
      x⁻¹ * (z * carayolSimilS w hstar φ_v) ∈ K' := by
    have heq : (x * (z⁻¹ * (carayolSimilS w hstar φ_v)⁻¹))⁻¹ =
        x⁻¹ * (z * carayolSimilS w hstar φ_v) := by
      rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, inv_inv,
        hz (carayolSimilS w hstar φ_v), mul_assoc z (carayolSimilS w hstar φ_v) x⁻¹,
        ← carayolSimilS_comm, ← mul_assoc z x⁻¹ (carayolSimilS w hstar φ_v), ← hz x⁻¹, mul_assoc]
    rw [← heq]; exact K'.inv_mem_iff.symm
  simp only [gPrimeHeckeWeight, Finset.sum_singleton, hiff]

private lemma splitT_pair_mem {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)} (w : New.FinPlace (cmCompositum F d))
    (hstar : star w ≠ w) (hne : w.below F ≠ w₁.below F)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hK₀_split : ∀ M ∈ New.localIntGL (Fin 2) (w.below F),
      carayolSplitUnitElem w hstar (Units.map φ_v.symm.toMonoidHom M) ∈ K₀)
    (L₁ : CarayolDim1Subspace (w.below F)) :
    ∃ L₂ : CarayolDim1Subspace (w.below F),
      carayolSimilCosetElem w hstar φ_v L₁ * (carayolSimilS w hstar φ_v)⁻¹ *
        carayolSimilCosetElem w hstar φ_v L₂ ∈ carayolSimilProIwahoriAt w₁ φ₁ K₀ := by
  let v := w.below F; let ϖ := New.uniformizer v
  let B₁ := New.basicCosetRep L₁.1
  have hB₁ : B₁ ∈ New.basicDoubleCoset (Fin 2) v 1 :=
    Eq.mp (congrArg (fun j ↦ B₁ ∈ New.basicDoubleCoset (Fin 2) v j) L₁.2)
      (New.basicCosetRep_mem_basicDoubleCoset L₁.1)
  have hdiag_sc (u : (New.LocField v)ˣ) : (TauCeti.diagGL ![u, u]).val = u.val • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hdiag : (TauCeti.diagGL ![ϖ, ϖ])⁻¹ = TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹] :=
    (eq_inv_of_mul_eq_one_left (Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp)).symm
  let X := TauCeti.diagGL ![ϖ, ϖ] * B₁⁻¹
  have hX : X ∈ New.basicDoubleCoset (Fin 2) v 1 := by
    have hvϖ : Valued.v ϖ.val = WithZero.exp (-1) := New.v_uniformizer v
    have hvϖi : Valued.v ϖ⁻¹.val = WithZero.exp 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hvϖ]; rfl
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, ?_⟩
    · have h0 : X.val a b = ϖ.val * B₁⁻¹.val a b := by
        change (TauCeti.diagGL ![ϖ, ϖ] * B₁⁻¹).val a b = _
        rw [Units.val_mul, hdiag_sc, smul_mul_assoc, one_mul]; rfl
      rw [h0, map_mul, hvϖ]
      exact le_trans (mul_le_mul_of_nonneg_left (hB₁.2.1 a b) zero_le)
        (le_of_eq (by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]))
    · have hXinv : X⁻¹ = B₁ * TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹] := by
        rw [show X = TauCeti.diagGL ![ϖ, ϖ] * B₁⁻¹ from rfl, _root_.mul_inv_rev, inv_inv, hdiag]
      have h0 : X⁻¹.val a b = B₁.val a b * ϖ⁻¹.val := by
        rw [hXinv, Units.val_mul, hdiag_sc, mul_smul_comm, mul_one]
        exact (mul_comm _ _).trans rfl
      rw [h0, map_mul, hvϖi]
      exact le_trans (mul_le_mul_of_nonneg_right (hB₁.1 a b) zero_le) (by rw [one_mul])
    · rw [show X = TauCeti.diagGL ![ϖ, ϖ] * B₁⁻¹ from rfl, Units.val_mul, Matrix.det_mul,
        map_mul, show (TauCeti.diagGL ![ϖ, ϖ]).val.det = ϖ.val * ϖ.val by
          rw [hdiag_sc, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, sq],
        map_mul, hvϖ, show (B₁⁻¹ : GL (Fin 2) (New.LocField v)).val.det = (B₁.val.det)⁻¹ from
          eq_inv_of_mul_eq_one_left (by rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, Matrix.det_one]), map_inv₀, hB₁.2.2]
      rfl
  let L₂ : CarayolDim1Subspace v := ⟨New.residueKer X.val, New.finrank_residueKer hX⟩
  let B₂ := New.basicCosetRep L₂.1
  have hB₂ : B₂ ∈ New.basicDoubleCoset (Fin 2) v 1 :=
    Eq.mp (congrArg (fun j ↦ B₂ ∈ New.basicDoubleCoset (Fin 2) v j) L₂.2)
      (New.basicCosetRep_mem_basicDoubleCoset L₂.1)
  have hBB : B₂ * TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹] * B₁ ∈ New.localIntGL (Fin 2) v := by
    have heq : (X * B₂⁻¹)⁻¹ = B₂ * TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹] * B₁ := by
      have hcomm : B₁ * TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹] = TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹] * B₁ :=
        Units.ext <| by rw [Units.val_mul, Units.val_mul, hdiag_sc, mul_smul_comm, smul_mul_assoc]; simp
      rw [show X = TauCeti.diagGL ![ϖ, ϖ] * B₁⁻¹ from rfl, _root_.mul_inv_rev,
        _root_.mul_inv_rev, inv_inv, inv_inv, hdiag, mul_assoc, hcomm, ← mul_assoc]
    rw [← heq]
    exact (New.localIntGL (Fin 2) v).inv_mem
      ((New.mul_inv_mem_localIntGL_iff hX hB₂).mpr (New.residueKer_basicCosetRep L₂.1).symm)
  let C (L : CarayolDim1Subspace v) := New.transposeGL (New.basicCosetRep L.1)
  let M := C L₁ * TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹] * C L₂
  have hM : M ∈ New.localIntGL (Fin 2) v := by
    have htr_d : Matrix.transpose (TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹]).val = (TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹]).val := by
      rw [hdiag_sc, Matrix.transpose_smul, Matrix.transpose_one]
    have htr : New.transposeGL (B₂ * TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹] * B₁) = M := Units.ext <| by
      dsimp only [M, C, B₁, B₂]
      change Matrix.transpose (B₂ * TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹] * B₁).val =
        (New.transposeGL (New.basicCosetRep L₁.1) * TauCeti.diagGL ![ϖ⁻¹, ϖ⁻¹] *
          New.transposeGL (New.basicCosetRep L₂.1)).val
      simp only [Units.val_mul, Matrix.transpose_mul, New.val_transposeGL, htr_d, mul_assoc]; rfl
    rw [← htr]
    simp only [New.localIntGL, New.mem_intGL, New.val_transposeGL, Matrix.transpose_apply,
      show (New.transposeGL _)⁻¹ = New.transposeGL _⁻¹ from Units.ext rfl]
    exact ⟨fun i j ↦ (New.mem_intGL.mp hBB).1 j i, fun i j ↦ (New.mem_intGL.mp hBB).2 j i⟩
  refine ⟨L₂, ?_⟩
  rw [splitUnit_mul_Sinv_splitUnit w hstar φ_v L₁ L₂]
  refine ⟨hK₀_split M hM, ?_⟩
  change carayolSimilLocalMatrixAt w₁ φ₁ (carayolSplitUnitElem w hstar _) ∈ New.proIwahori
  rw [carayolSimilLocalMatrixAt_splitUnit_ne w₁ φ₁ hstar hne]; exact New.proIwahori.one_mem

private lemma splitT_inv_exists_fwd {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)} (w : New.FinPlace (cmCompositum F d))
    (hstar : star w ≠ w) (hne : w.below F ≠ w₁.below F)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hK₀_v_int : ∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      e_u ∈ New.idelesUnitOff ∅ ∧
      u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
      Units.map φ_v.toMonoidHom (D.evalAt (w.below F) q_u) ∈ New.localIntGL (Fin 2) (w.below F))
    (hK₀_split : ∀ M ∈ New.localIntGL (Fin 2) (w.below F),
      carayolSplitUnitElem w hstar (Units.map φ_v.symm.toMonoidHom M) ∈ K₀)
    (y : carayolSimilAdelic D d) (L₁ : CarayolDim1Subspace (w.below F))
    (hL₁ : y⁻¹ * carayolSimilCosetElem w hstar φ_v L₁ ∈ carayolSimilProIwahoriAt w₁ φ₁ K₀) :
    ∃ L₂ : CarayolDim1Subspace (w.below F),
      y * ((carayolSimilS w hstar φ_v)⁻¹ * carayolSimilCosetElem w hstar φ_v L₂) ∈
        carayolSimilProIwahoriAt w₁ φ₁ K₀ := by
  have hbT := isHeckeRightBalancedG'_splitT w₁ φ₁ w hstar hne φ_v
    (fun u hu ↦ let ⟨e, q, _, h1, h2⟩ := hK₀_v_int u hu; ⟨e, q, h1, h2⟩) hK₀_split
  obtain ⟨L₂', hL₂'⟩ := splitT_pair_mem w₁ φ₁ w hstar hne φ_v hK₀_split L₁
  obtain ⟨π, hπ⟩ := hbT (y⁻¹ * carayolSimilCosetElem w hstar φ_v L₁)⁻¹
    ((carayolSimilProIwahoriAt w₁ φ₁ K₀).inv_mem hL₁)
  let L₂ := π.symm L₂'
  obtain ⟨_, _, k', hk', hmul⟩ := hπ L₂ (by simp)
  have hk_eq : (y⁻¹ * carayolSimilCosetElem w hstar φ_v L₁)⁻¹ * carayolSimilCosetElem w hstar φ_v L₂ =
      carayolSimilCosetElem w hstar φ_v L₂' * k' := by
    dsimp only [L₂] at hmul; rwa [π.apply_symm_apply] at hmul
  have h1 : y = carayolSimilCosetElem w hstar φ_v L₁ *
      (y⁻¹ * carayolSimilCosetElem w hstar φ_v L₁)⁻¹ := by group
  have heq : y * ((carayolSimilS w hstar φ_v)⁻¹ * carayolSimilCosetElem w hstar φ_v L₂) =
      (carayolSimilCosetElem w hstar φ_v L₁ * (carayolSimilS w hstar φ_v)⁻¹ *
        carayolSimilCosetElem w hstar φ_v L₂') * k' := by
    calc y * ((carayolSimilS w hstar φ_v)⁻¹ * carayolSimilCosetElem w hstar φ_v L₂)
        = carayolSimilCosetElem w hstar φ_v L₁ *
            ((y⁻¹ * carayolSimilCosetElem w hstar φ_v L₁)⁻¹ *
              ((carayolSimilS w hstar φ_v)⁻¹ * carayolSimilCosetElem w hstar φ_v L₂)) := by
            conv_lhs => rw [h1]
            rw [mul_assoc]
      _ = carayolSimilCosetElem w hstar φ_v L₁ *
            ((y⁻¹ * carayolSimilCosetElem w hstar φ_v L₁)⁻¹ *
              (carayolSimilCosetElem w hstar φ_v L₂ * (carayolSimilS w hstar φ_v)⁻¹)) := by
            rw [← carayolSimilS_inv_comm w hstar φ_v (carayolSimilCosetElem w hstar φ_v L₂)]
      _ = carayolSimilCosetElem w hstar φ_v L₁ *
            ((carayolSimilCosetElem w hstar φ_v L₂' * k') * (carayolSimilS w hstar φ_v)⁻¹) := by
            rw [← mul_assoc (y⁻¹ * carayolSimilCosetElem w hstar φ_v L₁)⁻¹, hk_eq]
      _ = carayolSimilCosetElem w hstar φ_v L₁ *
            (carayolSimilCosetElem w hstar φ_v L₂' * ((carayolSimilS w hstar φ_v)⁻¹ * k')) := by
            rw [mul_assoc (carayolSimilCosetElem w hstar φ_v L₂'),
              ← carayolSimilS_inv_comm w hstar φ_v k']
      _ = carayolSimilCosetElem w hstar φ_v L₁ *
            (((carayolSimilS w hstar φ_v)⁻¹ * carayolSimilCosetElem w hstar φ_v L₂') * k') := by
            rw [← mul_assoc (carayolSimilCosetElem w hstar φ_v L₂'),
              carayolSimilS_inv_comm w hstar φ_v (carayolSimilCosetElem w hstar φ_v L₂')]
      _ = _ := by simp only [mul_assoc]
  exact ⟨L₂, by rw [heq]; exact (carayolSimilProIwahoriAt w₁ φ₁ K₀).mul_mem hL₂' hk'⟩

open Classical in
/-- Split `T_v` weight inversion: `W_{z⁻¹ * h_S⁻¹ * h_L}(x) = W_{z * h_L}(x⁻¹)`. -/
lemma gPrimeHeckeWeight_splitT_inv {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {K₀ : Subgroup (carayolSimilAdelic D d)} (w : New.FinPlace (cmCompositum F d))
    (hstar : star w ≠ w) (hne : w.below F ≠ w₁.below F)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hK₀_v_int : ∀ u ∈ K₀, ∃ (e_u : (New.𝔸f (cmCompositum F d))ˣ) (q_u : D.QuatAdelic),
      e_u ∈ New.idelesUnitOff ∅ ∧
      u.1 = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_u *
        carayolQuatInclAdelic D (cmCompositum F d) q_u ∧
      Units.map φ_v.toMonoidHom (D.evalAt (w.below F) q_u) ∈ New.localIntGL (Fin 2) (w.below F))
    (hK₀_split : ∀ M ∈ New.localIntGL (Fin 2) (w.below F),
      carayolSplitUnitElem w hstar (Units.map φ_v.symm.toMonoidHom M) ∈ K₀)
    (z : carayolSimilAdelic D d) (hz : ∀ y, y * z = z * y)
    [Fintype (CarayolDim1Subspace (w.below F))] (x : carayolSimilAdelic D d) :
    gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀) Finset.univ (fun _ ↦ (1 : ℂ))
        (fun L ↦ z⁻¹ * ((carayolSimilS w hstar φ_v)⁻¹ * carayolSimilCosetElem w hstar φ_v L)) x =
      gPrimeHeckeWeight D (carayolSimilProIwahoriAt w₁ φ₁ K₀) Finset.univ (fun _ ↦ (1 : ℂ))
        (fun L ↦ z * carayolSimilCosetElem w hstar φ_v L) x⁻¹ := by
  let K' := carayolSimilProIwahoriAt w₁ φ₁ K₀
  let v := w.below F
  let h_L (L : CarayolDim1Subspace v) := carayolSimilCosetElem w hstar φ_v L
  let h_S := carayolSimilS w hstar φ_v
  have hbT := isHeckeRightBalancedG'_splitT w₁ φ₁ w hstar hne φ_v
    (fun u hu ↦ let ⟨e, q, _, h1, h2⟩ := hK₀_v_int u hu; ⟨e, q, h1, h2⟩) hK₀_split
  have hpair (L₁ : CarayolDim1Subspace v) : ∃ L₂ : CarayolDim1Subspace v, h_L L₁ * h_S⁻¹ * h_L L₂ ∈ K' :=
    splitT_pair_mem w₁ φ₁ w hstar hne φ_v hK₀_split L₁
  let y := x * z⁻¹
  dsimp only [gPrimeHeckeWeight]
  have heq1 : (∑ L ∈ Finset.univ,
        if x * (z⁻¹ * ((carayolSimilS w hstar φ_v)⁻¹ * carayolSimilCosetElem w hstar φ_v L)) ∈
          carayolSimilProIwahoriAt w₁ φ₁ K₀ then (1 : ℂ) else 0) =
      ∑ L ∈ Finset.univ, if y * (h_S⁻¹ * h_L L) ∈ K' then (1 : ℂ) else 0 :=
    Finset.sum_congr rfl fun L _ ↦ by rw [← mul_assoc]
  have heq2 : (∑ L ∈ Finset.univ,
        if x⁻¹ * (z * carayolSimilCosetElem w hstar φ_v L) ∈
          carayolSimilProIwahoriAt w₁ φ₁ K₀ then (1 : ℂ) else 0) =
      ∑ L ∈ Finset.univ, if y⁻¹ * h_L L ∈ K' then (1 : ℂ) else 0 :=
    Finset.sum_congr rfl fun L _ ↦ by
      have hinv : y⁻¹ = x⁻¹ * z := by
        rw [show y = x * z⁻¹ from rfl, _root_.mul_inv_rev, inv_inv, hz]
      rw [hinv, mul_assoc]
  rw [heq1, heq2]
  by_cases hex : ∃ L₂, y * (h_S⁻¹ * h_L L₂) ∈ K'
  · obtain ⟨L₂, hL₂⟩ := hex
    have huniq₂ : ∀ L : CarayolDim1Subspace v, y * (h_S⁻¹ * h_L L) ∈ K' → L = L₂ := fun L hL ↦
      splitT_local_uniq w₁ φ₁ w hstar φ_v hK₀_v_int
        (by have heq : (h_L L)⁻¹ * h_L L₂ = (y * (h_S⁻¹ * h_L L))⁻¹ * (y * (h_S⁻¹ * h_L L₂)) := by group
            rw [heq]; exact K'.mul_mem (K'.inv_mem hL) hL₂)
    obtain ⟨L₁', hL₁'⟩ := hpair L₂
    obtain ⟨π, hπ⟩ := hbT (y * (h_S⁻¹ * h_L L₂))⁻¹ (K'.inv_mem hL₂)
    let L₁ := π.symm L₁'
    obtain ⟨_, _, k', hk', hmul⟩ := hπ L₁ (Finset.mem_univ _)
    have hk_eq : (y * (h_S⁻¹ * h_L L₂))⁻¹ * h_L L₁ = h_L L₁' * k' := by
      dsimp only [L₁] at hmul
      rwa [π.apply_symm_apply] at hmul
    have hL₁ : y⁻¹ * h_L L₁ ∈ K' := by
      have heq : y⁻¹ * h_L L₁ = (h_L L₂ * h_S⁻¹ * h_L L₁') * k' := by
        have h1 : y⁻¹ = h_S⁻¹ * h_L L₂ * (y * (h_S⁻¹ * h_L L₂))⁻¹ := by group
        rw [h1, mul_assoc (h_S⁻¹ * h_L L₂), hk_eq,
          ← carayolSimilS_inv_comm w hstar φ_v (h_L L₂), ← mul_assoc]
      rw [heq]; exact K'.mul_mem hL₁' hk'
    have huniq₁ : ∀ L : CarayolDim1Subspace v, y⁻¹ * h_L L ∈ K' → L = L₁ := fun L hL ↦
      splitT_local_uniq w₁ φ₁ w hstar φ_v hK₀_v_int
        (by have heq : (h_L L)⁻¹ * h_L L₁ = (y⁻¹ * h_L L)⁻¹ * (y⁻¹ * h_L L₁) := by group
            rw [heq]; exact K'.mul_mem (K'.inv_mem hL) hL₁)
    rw [Finset.sum_eq_single L₂ (fun L _ hne ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hne (huniq₂ L h)))
        (fun h ↦ False.elim (h (Finset.mem_univ _))), ite_eq_left_iff.mpr fun h ↦ False.elim (h hL₂),
      Finset.sum_eq_single L₁ (fun L _ hne ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hne (huniq₁ L h)))
        (fun h ↦ False.elim (h (Finset.mem_univ _))), ite_eq_left_iff.mpr fun h ↦ False.elim (h hL₁)]
  · have hex₁ : ¬ ∃ L₁, y⁻¹ * h_L L₁ ∈ K' := by
      rintro ⟨L₁, hL₁⟩
      dsimp only [h_L, K'] at hL₁
      obtain ⟨L₂, hL₂⟩ := splitT_inv_exists_fwd w₁ φ₁ w hstar hne φ_v hK₀_v_int hK₀_split y L₁ hL₁
      dsimp only [h_S, h_L, K'] at hex; exact hex ⟨L₂, hL₂⟩
    rw [Finset.sum_eq_zero fun L _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hex ⟨L, h⟩),
      Finset.sum_eq_zero fun L _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hex₁ ⟨L, h⟩)]

end WeightInversion

end Lib.HilbertGalois.Carayol
