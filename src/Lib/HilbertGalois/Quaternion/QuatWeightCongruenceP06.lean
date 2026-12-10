module

public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
public import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP05
public import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP06Aux2
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.QuatPadicModel
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP02
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Quaternion Matrix Kronecker nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QWC

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section UniformClosure
open scoped Pointwise

lemma exists_supercuspidal_padicModel_eq_transporterLinearMap
    (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (v₀ : New.FinPlace F)
    (φ_v₀ : D.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (k : ℕ) (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ) (c_idemp : ℂ)
    (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ)
    (hbiinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
      f_GL2 (u * g) = f_GL2 g ∧ f_GL2 (g * u) = f_GL2 g)
    (hcent_gl2 : ∀ (u : (New.LocInt v₀)ˣ) (g : GL (Fin 2) (New.LocField v₀)),
      f_GL2 (Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.map (algebraMap (New.LocInt v₀) (New.LocField v₀)).toMonoidHom u) * g) =
        ((ω u)⁻¹ : ℂ) * f_GL2 g)
    (hidemp : ∀ g : GL (Fin 2) (New.LocField v₀),
      c_idemp * (∑' r : New.localIntGL (Fin 2) v₀ ⧸
          (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀),
        f_GL2 r.out.1 * f_GL2 (r.out.1⁻¹ * g)) = f_GL2 g)
    (K' K₀ : Subgroup D.QuatAdelic)
    (hK'_open : IsOpen (K' : Set D.QuatAdelic)) (hK'_cpt : IsCompact (K' : Set D.QuatAdelic))
    (hK₀_open : IsOpen (K₀ : Set D.QuatAdelic))
    (hK₀_le : K₀ ≤ K')
    (hK'_away : ∀ u ∈ K', D.evalAt v₀ u = 1 → u ∈ K₀)
    (hK₀_char : ∀ u ∈ K', u ∈ K₀ ↔ Units.map φ_v₀.toMonoidHom (D.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D K' v₀ φ_v₀)
    (hcent : ∀ a : Fˣ, D.centerUnitsHom a ∈ D.centerUnitsIn K' →
      ∃ u : (New.LocInt v₀)ˣ, (u : New.LocField v₀) = algebraMap F (New.LocField v₀) a.1 ∧
        (ω u : ℂ) = (Algebra.norm ℚ (a : F) : ℂ))
    (T : Set (InfinitePlace F)) [DecidablePred (· ∈ T)]
    (c : D.QuatAdelic) (y : QuatWeightIdx F (QuatWeight.parallel k))
    (w : QuatWeight F)
    (hw2 : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hwk : ∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ))
    (hwT : ∀ τ ∉ T, w.k τ = k ∧ w.detPow τ = 0)
    (k₀ : K')
    (β ξ : (∀ τ : T, Fin (w.k τ.1 - 2 + 1)) → PadicAlgCl ℓ) :
    ∃ (φ : DefiniteQuatFn D w)
      (M : Matrix (QuatWeightIdx F (QuatWeight.parallel k)) (QuatWeightIdx F w) (PadicAlgCl ℓ)),
      IsSupercuspidalForm D w K' K₀ v₀ φ_v₀ c_idemp f_GL2 φ ∧
      (∀ z : InfinitePlace F → GL (Fin 2) (PadicAlgCl ℓ), (∀ τ ∈ T, z τ = 1) →
        quatPadicWeightMatrix ℓ (QuatWeight.parallel k) z * M *
          quatPadicWeightMatrix ℓ w (fun τ ↦ (z τ)⁻¹) = M) ∧
      quatPadicModel D ℓ (QuatWeight.parallel k) w M φ =
        transporterLinearMap D hdef ℓ k K' hK'_open hK'_cpt T c y fun x ↦
          New.ιℓ (f_GL2 (Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (x⁻¹ * k₀).1))) *
            (β ⬝ᵥ quatPadicWeightMatrixOn ℓ Subtype.val w
              (fun τ : T ↦ (quatPadicComponent D ℓ τ.1 (c * x.1))⁻¹) *ᵥ ξ) := by
  classical
  let e₀ := quatWeightIdxEquiv T (QuatWeight.parallel k)
  let e_w := quatWeightIdxEquiv T w
  let castTc := qwcCastTc k T w hwT
  let M := qwcM ℓ k T y w hwT β
  let ψ_raw := qwcPsiRaw ℓ D v₀ φ_v₀ k f_GL2 T y w hwT k₀.1 ξ
  have hψ_right (x : D.QuatAdelic) (u : K₀) : ψ_raw (x * u.1) = ψ_raw x :=
    qwcPsiRaw_right ℓ D v₀ φ_v₀ k m f_GL2 hbiinv K' K₀ hK₀_le hK₀_char T y w hwT k₀.1 ξ x u
  have hψ_z (x : D.QuatAdelic) {a : Fˣ} (ha : D.centerUnitsHom a ∈ D.centerUnitsIn K') :
      ψ_raw (x * D.diagEmb (D.centerUnitsHom a)) =
        ((Algebra.norm ℚ (a : F) : ℂ) ^ (k - 2)) • ψ_raw x :=
    qwcPsiRaw_z ℓ D v₀ φ_v₀ k hk_odd hk3 ω m f_GL2 hbiinv hcent_gl2 K' K₀ hK'_cpt hK₀_le
      hK'_away hK₀_char hmax_v₀ hcent T y w hwT k₀.1 ξ x ha
  let φ := qwcPhi D hdef K' hK'_open hK'_cpt c w ψ_raw
  have hφ_mem : φ ∈ DefiniteQuatForms D w K₀ :=
    qwcPhi_mem D hdef K' K₀ hK'_open hK'_cpt hK₀_open hK₀_le c k hk3 w hw2 hwk ψ_raw hψ_right hψ_z
  have hφ_right : ∀ u ∈ K₀, ∀ g : D.QuatAdelic, φ (g * u) = φ g := hφ_mem.2.2
  have hφ_sc : IsSupercuspidalForm D w K' K₀ v₀ φ_v₀ c_idemp f_GL2 φ := by
    refine ⟨hφ_mem, ?_⟩
    let K_gl2 : Subgroup (GL (Fin 2) (New.LocField v₀)) := New.localIntGL (Fin 2) v₀
    let C_gl2 : Subgroup K_gl2 := (New.localCongruence (Fin 2) v₀ m).subgroupOf K_gl2
    let _ : CompactSpace K_gl2 := inferInstance
    have hC_open : IsOpen (C_gl2 : Set K_gl2) :=
      New.isOpen_localCongruence.preimage continuous_subtypeVal
    have : Finite (K_gl2 ⧸ C_gl2) := Subgroup.quotient_finite_of_isOpen C_gl2 hC_open
    have : Fintype (K_gl2 ⧸ C_gl2) := Fintype.ofFinite _
    let _ := isTopologicalRing_adelicRing D
    let _ : CompactSpace K' := isCompact_iff_compactSpace.mp hK'_cpt
    have hK₀_sub_open : IsOpen (K₀.subgroupOf K' : Set K') :=
      hK₀_open.preimage continuous_subtypeVal
    have : Finite (K' ⧸ K₀.subgroupOf K') := Subgroup.quotient_finite_of_isOpen _ hK₀_sub_open
    have : Fintype (K' ⧸ K₀.subgroupOf K') := Fintype.ofFinite _
    let ψ_hom : K' →* K_gl2 :=
      { toFun u := ⟨Units.map φ_v₀.toMonoidHom (D.evalAt v₀ u.1), hmax_v₀.2 u.1 u.2⟩
        map_one' := Subtype.ext (by simp)
        map_mul' u₁ u₂ := Subtype.ext (by simp) }
    have hψ_surj : Function.Surjective ψ_hom := fun ⟨g, gk, hgk⟩ ↦ by
      refine ⟨⟨D.singleQuatUnit v₀ (Units.map φ_v₀.symm.toMonoidHom
          (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) gk)),
        hmax_v₀.1 gk⟩, Subtype.ext (Units.ext ?_)⟩
      change φ_v₀ (D.evalAt v₀ (D.singleQuatUnit v₀ _)).val = g.val
      rw [evalAt_singleQuatUnit_eq]
      change φ_v₀ (φ_v₀.symm _) = _
      rw [AlgEquiv.apply_symm_apply, ← hgk]; rfl
    let toKgl2 : (K' ⧸ K₀.subgroupOf K') → (K_gl2 ⧸ C_gl2) :=
      Quotient.lift (fun u : K' ↦ QuotientGroup.mk (s := C_gl2) (ψ_hom u)) fun u₁ u₂ h ↦
        QuotientGroup.eq.mpr (by
          rw [Subgroup.mem_subgroupOf, ← map_inv, ← map_mul]
          exact (hK₀_char (u₁.1⁻¹ * u₂.1) (K'.mul_mem (K'.inv_mem u₁.2) u₂.2)).mp
            ((@QuotientGroup.leftRel_apply K' _ (K₀.subgroupOf K')).mp h))
    have hto_bij : Function.Bijective toKgl2 := by
      constructor
      · intro q₁ q₂ h
        refine Quotient.inductionOn₂ q₁ q₂ (fun u₁ u₂ h ↦ ?_) h
        refine QuotientGroup.eq.mpr ((hK₀_char _ (K'.mul_mem (K'.inv_mem u₁.2) u₂.2)).mpr ?_)
        have h' := QuotientGroup.eq.mp h
        rw [Subgroup.mem_subgroupOf] at h'
        simpa [ψ_hom] using h'
      · intro r
        refine Quotient.inductionOn r (fun x ↦ ?_)
        obtain ⟨u, hu⟩ := hψ_surj x
        exact ⟨QuotientGroup.mk u, by simp [toKgl2, hu]⟩
    let e_quot : (K' ⧸ K₀.subgroupOf K') ≃ (K_gl2 ⧸ C_gl2) := Equiv.ofBijective toKgl2 hto_bij
    have he_quot_apply (u : K') :
        e_quot (QuotientGroup.mk u) = QuotientGroup.mk (ψ_hom u) := rfl
    ext g idx'
    simp only [quatConvOp, localProjTestFn]
    let ι_quot : (K' ⧸ K₀.subgroupOf K') → (D.QuatAdelic ⧸ K₀) :=
      fun q' ↦ QuotientGroup.mk q'.out.1
    have hι_inj : Function.Injective ι_quot := fun q₁ q₂ h ↦ by
      have h' := QuotientGroup.eq.mp h
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
      exact QuotientGroup.eq.mpr h'
    have hzero (q : D.QuatAdelic ⧸ K₀) (hq : q ∉ (Finset.univ.image ι_quot : Finset _)) :
        (if q.out ∈ K' then c_idemp * f_GL2 (Units.map φ_v₀.toMonoidHom (D.evalAt v₀ q.out)) else 0) •
          φ (g * q.out) = 0 := by
      have hnq : q.out ∉ K' := fun h ↦ hq (Finset.mem_image.mpr ⟨QuotientGroup.mk ⟨q.out, h⟩, Finset.mem_univ _, by
        obtain ⟨u₀, hu₀⟩ := QuotientGroup.mk_out_eq_mul (K₀.subgroupOf K') ⟨q.out, h⟩
        dsimp only [ι_quot]
        conv_rhs => rw [← QuotientGroup.out_eq' q]
        apply QuotientGroup.eq.mpr
        have hcoe : (QuotientGroup.mk (s := K₀.subgroupOf K') ⟨q.out, h⟩).out.1 = q.out * u₀.1.1 := by
          simpa [Subgroup.coe_mul] using congrArg (fun x : K' ↦ x.1) hu₀
        rw [hcoe, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact K₀.inv_mem u₀.2⟩)
      simp [hnq]
    rw [tsum_eq_sum (s := Finset.univ.image ι_quot) (fun q hq ↦ hzero q hq),
      Finset.sum_image (fun q₁ _ q₂ _ h ↦ hι_inj h)]
    have hterm_quot (q' : K' ⧸ K₀.subgroupOf K') :
        (if (ι_quot q').out ∈ K' then
            c_idemp * f_GL2 (Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (ι_quot q').out)) else 0) •
          φ (g * (ι_quot q').out) =
        (c_idemp * f_GL2 (ψ_hom q'.out).1) • φ (g * q'.out.1) := by
      obtain ⟨u₀, hu₀⟩ := QuotientGroup.mk_out_eq_mul K₀ q'.out.1
      have hmem_out : (ι_quot q').out ∈ K' := by
        rw [hu₀]; exact K'.mul_mem q'.out.2 (hK₀_le u₀.2)
      have hu_gl2 : Units.map φ_v₀.toMonoidHom (D.evalAt v₀ u₀.1) ∈ New.localCongruence (Fin 2) v₀ m :=
        (hK₀_char u₀.1 (hK₀_le u₀.2)).mp u₀.2
      have hf_eq : f_GL2 (Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (ι_quot q').out)) =
          f_GL2 (ψ_hom q'.out).1 := by
        rw [hu₀, map_mul, map_mul]
        exact (hbiinv _ hu_gl2 _).2
      have hφ_eq : φ (g * (ι_quot q').out) = φ (g * q'.out.1) := by
        rw [hu₀, ← mul_assoc]; exact hφ_right u₀.1 u₀.2 (g * q'.out.1)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem_out h), hf_eq, hφ_eq]
    simp_rw [hterm_quot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum_q : (∑ q' : K' ⧸ K₀.subgroupOf K',
        (c_idemp * f_GL2 (ψ_hom q'.out).1) * φ (g * q'.out.1) idx') =
        ∑ q_g ∈ transporterFinset D hdef K' hK'_open hK'_cpt c g,
          ∑ r : K_gl2 ⧸ C_gl2,
            (c_idemp * f_GL2 r.out.1) *
              D.weightRep w q_g.out⁻¹
                (fun i' ↦ f_GL2 (r.out.1⁻¹ *
                    Units.map φ_v₀.toMonoidHom (D.evalAt v₀ ((c⁻¹ * D.diagEmb q_g.out * g)⁻¹ * k₀.1))) *
                  New.ιℓ.symm (ξ (e_w i').1 * (if castTc (e_w i').2 = (e₀ y).2 then 1 else 0))) idx' := by
      have htrans (q' : K' ⧸ K₀.subgroupOf K') :
          transporterFinset D hdef K' hK'_open hK'_cpt c (g * q'.out.1) =
            transporterFinset D hdef K' hK'_open hK'_cpt c g := by
        ext q_g; simp only [mem_transporterFinset_iff, ← mul_assoc]
        exact K'.mul_mem_cancel_right q'.out.2
      simp_rw [φ, qwcPhi, htrans, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q_g _ ↦ ?_
      refine Fintype.sum_equiv e_quot _ _ fun q' ↦ ?_
      have heq_mk : e_quot q' = QuotientGroup.mk (ψ_hom q'.out) := by
        conv_lhs => rw [← QuotientGroup.out_eq' q', he_quot_apply]
      obtain ⟨uc, huc⟩ := QuotientGroup.mk_out_eq_mul C_gl2 (ψ_hom q'.out)
      have huc_gl2 : uc.1.1 ∈ New.localCongruence (Fin 2) v₀ m := uc.2
      have huc_inv : uc.1.1⁻¹ ∈ New.localCongruence (Fin 2) v₀ m :=
        (New.localCongruence (Fin 2) v₀ m).inv_mem uc.2
      have hr_eq : (e_quot q').out.1 = (ψ_hom q'.out).1 * uc.1.1 := by
        rw [heq_mk]; exact congrArg (fun z : K_gl2 ↦ z.1) huc
      have hf1 : f_GL2 (e_quot q').out.1 = f_GL2 (ψ_hom q'.out).1 := by
        rw [hr_eq]; exact (hbiinv _ huc_gl2 _).2
      have hψ_val : ψ_raw (c⁻¹ * D.diagEmb q_g.out * (g * q'.out.1)) =
          fun i' ↦ f_GL2 ((e_quot q').out.1⁻¹ *
              Units.map φ_v₀.toMonoidHom (D.evalAt v₀ ((c⁻¹ * D.diagEmb q_g.out * g)⁻¹ * k₀.1))) *
            New.ιℓ.symm (ξ (e_w i').1 * (if castTc (e_w i').2 = (e₀ y).2 then 1 else 0)) := by
        ext i'; dsimp only [ψ_raw, qwcPsiRaw]; congr 1
        have hmul_ev : Units.map φ_v₀.toMonoidHom
            (D.evalAt v₀ ((c⁻¹ * D.diagEmb q_g.out * (g * q'.out.1))⁻¹ * k₀.1)) =
            (ψ_hom q'.out).1⁻¹ *
              Units.map φ_v₀.toMonoidHom (D.evalAt v₀ ((c⁻¹ * D.diagEmb q_g.out * g)⁻¹ * k₀.1)) := by
          rw [show (c⁻¹ * D.diagEmb q_g.out * (g * q'.out.1))⁻¹ * k₀.1 =
              q'.out.1⁻¹ * ((c⁻¹ * D.diagEmb q_g.out * g)⁻¹ * k₀.1) by group]
          simp [ψ_hom]
        have hr_inv : ((e_quot q').out.1)⁻¹ = uc.1.1⁻¹ * (ψ_hom q'.out).1⁻¹ := by
          rw [hr_eq, _root_.mul_inv_rev]
        rw [hmul_ev, hr_inv, mul_assoc uc.1.1⁻¹]
        exact ((hbiinv _ huc_inv _).1).symm
      rw [hf1, hψ_val]
    rw [hsum_q]
    refine Finset.sum_congr rfl fun q_g _ ↦ ?_
    let C_vec : QuatWeightSpace F w := fun i' ↦
      New.ιℓ.symm (ξ (e_w i').1 * (if castTc (e_w i').2 = (e₀ y).2 then 1 else 0))
    let h_gl2 : GL (Fin 2) (New.LocField v₀) :=
      Units.map φ_v₀.toMonoidHom (D.evalAt v₀ ((c⁻¹ * D.diagEmb q_g.out * g)⁻¹ * k₀.1))
    have hid := hidemp h_gl2
    rw [tsum_fintype] at hid
    have hsmul_r (r : K_gl2 ⧸ C_gl2) :
        (c_idemp * f_GL2 r.out.1) *
          D.weightRep w q_g.out⁻¹ (fun i' ↦ f_GL2 (r.out.1⁻¹ * h_gl2) * C_vec i') idx' =
        c_idemp * (f_GL2 r.out.1 * f_GL2 (r.out.1⁻¹ * h_gl2)) *
          D.weightRep w q_g.out⁻¹ C_vec idx' := by
      have hvec : (fun i' ↦ f_GL2 (r.out.1⁻¹ * h_gl2) * C_vec i') = f_GL2 (r.out.1⁻¹ * h_gl2) • C_vec := rfl
      rw [hvec, map_smul, Pi.smul_apply, smul_eq_mul]; ring
    change (∑ r : K_gl2 ⧸ C_gl2,
        (c_idemp * f_GL2 r.out.1) *
          D.weightRep w q_g.out⁻¹ (fun i' ↦ f_GL2 (r.out.1⁻¹ * h_gl2) * C_vec i') idx') = _
    simp_rw [hsmul_r, ← Finset.sum_mul]
    rw [show (∑ r : K_gl2 ⧸ C_gl2, c_idemp * (f_GL2 r.out.1 * f_GL2 (r.out.1⁻¹ * h_gl2))) = f_GL2 h_gl2 by
      rw [← Finset.mul_sum]; exact hid]
    have hvec2 : ψ_raw (c⁻¹ * D.diagEmb q_g.out * g) = f_GL2 h_gl2 • C_vec := rfl
    rw [hvec2, map_smul, Pi.smul_apply, smul_eq_mul]
  have hM_intertwine : ∀ z : InfinitePlace F → GL (Fin 2) (PadicAlgCl ℓ), (∀ τ ∈ T, z τ = 1) →
      quatPadicWeightMatrix ℓ (QuatWeight.parallel k) z * M *
        quatPadicWeightMatrix ℓ w (fun τ ↦ (z τ)⁻¹) = M :=
    qwcM_intertwine ℓ k T y w hwT β
  refine ⟨φ, M, hφ_sc, hM_intertwine, ?_⟩
  ext ⟨g, i⟩
  simp only [quatPadicModel, transporterLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hvec_g : (fun idx' ↦ New.ιℓ (φ g idx')) =
      ∑ q ∈ transporterFinset D hdef K' hK'_open hK'_cpt c g,
        quatPadicWeightMatrix ℓ w (fun τ ↦ (quatPadicComponent D ℓ τ (D.diagEmb q.out))⁻¹) *ᵥ
          fun idx'' ↦ New.ιℓ (ψ_raw (c⁻¹ * D.diagEmb q.out * g) idx'') := by
    ext idx'
    simp only [φ, qwcPhi, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [ιℓ_weightRep']
    congr 1; ext τ; simp [quatPadicComponent_diagEmb, map_inv]
  rw [hvec_g, Matrix.mulVec_sum, Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  let x_q := c⁻¹ * D.diagEmb q.out * g
  have hmem_xq : c⁻¹ * D.diagEmb q.out * g ∈ K' := (mem_transporterFinset_iff D hdef K' hK'_open hK'_cpt c g q).mp hq
  split_ifs
  change _ = offPlaceTwist D ℓ k T c x_q i y *
      (New.ιℓ (f_GL2 (Units.map φ_v₀.toMonoidHom (D.evalAt v₀ (x_q⁻¹ * k₀.1)))) *
        (β ⬝ᵥ quatPadicWeightMatrixOn ℓ Subtype.val w
          (fun τ : T ↦ (quatPadicComponent D ℓ τ.1 (c * x_q))⁻¹) *ᵥ ξ))
  have hcx_inv : (fun τ ↦ (quatPadicComponent D ℓ τ (c * x_q))⁻¹) =
      fun τ ↦ (quatPadicComponent D ℓ τ g)⁻¹ * (quatPadicComponent D ℓ τ (D.diagEmb q.out))⁻¹ := by
    ext τ; have : c * x_q = D.diagEmb q.out * g := by dsimp [x_q]; group
    rw [this, map_mul, _root_.mul_inv_rev]
  rw [Matrix.mulVec_mulVec (M := quatPadicWeightMatrix ℓ w _), ← quatPadicWeightMatrix_mul', ← hcx_inv,
    Matrix.mulVec_mulVec (M := M), quatPadicWeightMatrix_mulIndicator ℓ T w]
  have hM_inter : M * quatPadicWeightMatrix ℓ w (Tᶜ.mulIndicator fun τ ↦ (quatPadicComponent D ℓ τ (c * x_q))⁻¹) =
      offPlaceTwist D ℓ k T c x_q * M := by
    let z_c : InfinitePlace F → GL (Fin 2) (PadicAlgCl ℓ) :=
      Tᶜ.mulIndicator fun τ ↦ quatPadicComponent D ℓ τ (c * x_q)
    have hz_T : ∀ τ ∈ T, z_c τ = 1 := fun τ hτ ↦ by
      simp [z_c, Set.mulIndicator_of_notMem (Set.notMem_compl_iff.mpr hτ)]
    have hz_eq := hM_intertwine z_c hz_T
    have hz_inv : (fun τ ↦ (z_c τ)⁻¹) =
        Tᶜ.mulIndicator fun τ ↦ (quatPadicComponent D ℓ τ (c * x_q))⁻¹ := by
      ext τ; by_cases hτ : τ ∈ T
      · simp [z_c, Set.mulIndicator_of_notMem (Set.notMem_compl_iff.mpr hτ)]
      · simp [z_c, Set.mulIndicator_of_mem (Set.mem_compl hτ)]
    rw [hz_inv] at hz_eq
    have hmul := congrArg (offPlaceTwist D ℓ k T c x_q * ·) hz_eq
    have h_id : offPlaceTwist D ℓ k T c x_q * quatPadicWeightMatrix ℓ (QuatWeight.parallel k) z_c = 1 := by
      rw [offPlaceTwist, ← quatPadicWeightMatrix_mul', ← quatPadicWeightMatrix_one' ℓ (QuatWeight.parallel k)]
      congr 1; ext τ; by_cases hτ : τ ∈ T <;> simp [z_c, hτ]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h_id, Matrix.one_mul] at hmul
    exact hmul
  rw [← Matrix.mul_assoc M, hM_inter, Matrix.mul_assoc (offPlaceTwist D ℓ k T c x_q),
    ← Matrix.mulVec_mulVec (M := offPlaceTwist D ℓ k T c x_q),
    ← Matrix.mulVec_mulVec (M := M)]
  have hT_vec := qwc_hT_vec ℓ D v₀ φ_v₀ k f_GL2 T c y w hwT k₀.1 β ξ x_q
  rw [hT_vec, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single y (fun r _ hr ↦ by simp [hr]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte]

end UniformClosure

end Lib.HilbertGalois.QWC
