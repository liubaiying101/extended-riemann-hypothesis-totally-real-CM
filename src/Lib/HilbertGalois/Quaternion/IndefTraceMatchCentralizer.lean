module

public import Lib.HilbertGalois.Quaternion.IndefTraceMatchUnfold
import Lib.HilbertGalois.Quaternion.GL2EllipticBijection
import Lib.HilbertGalois.Quaternion.GL2EllipticSupport
import Lib.HilbertGalois.Quaternion.IndefTraceMatchSpan
import Lib.HilbertGalois.Quaternion.OrbitalConjugacyBase
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma centralizer_iso (D : QuatAlg F) (e : AdelicSplitIso D) (𝔫 : (Ideal (𝓞 F))⁰)
    {δ : D.Carrierˣ} {γ : GL (Fin 2) F} (hγ : IsTotallyImaginaryElliptic γ)
    (htr : D.trd δ.val = Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) (hnrd : D.nrd δ.val = (γ.det : F)) :
    ∃ (h₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (θ : elemCentralizer δ ≃* elemCentralizer γ),
      e.toMulEquiv (D.diagEmb δ) = h₀⁻¹ * diagEmb γ * h₀ ∧
      (∀ t : elemCentralizer δ, e.toMulEquiv (D.diagEmb t.1) = h₀⁻¹ * diagEmb (θ t).1 * h₀) ∧
      (∀ t : elemCentralizer δ, t.1 ∈ D.centerUnitsIn (D.K1Quat e 𝔫) ↔ (θ t).1 ∈ gl2CenterUnitsIn 𝔫) := by
  let K := D.K1Quat e 𝔫; let Z_D := D.centerUnitsIn K; let Z_G := gl2CenterUnitsIn 𝔫
  obtain ⟨h₀, hh₀⟩ := exists_adelic_conj_of_matching_trd_nrd D e hγ htr hnrd
  have hnc := quat_not_center_of_ell hγ htr hnrd
  have hnrd_eq (a b : F) : (a • (1 : Matrix (Fin 2) (Fin 2) F) + b • γ.val).det =
      D.nrd (a • (1 : D.Carrier) + b • δ.val) := by
    have hL : (a • (1 : Matrix (Fin 2) (Fin 2) F) + b • γ.val).det =
        a ^ 2 + a * b * Matrix.trace γ.val + b ^ 2 * (γ.det : F) := by
      simp only [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, Matrix.trace_fin_two]; simp; ring
    rw [hL, show D.nrd (a • (1 : D.Carrier) + b • δ.val) =
      a ^ 2 + a * b * D.trd δ.val + b ^ 2 * D.nrd δ.val by simp [QuatAlg.nrd, quatNrd, QuatAlg.trd, quatTrd]; ring,
      htr, hnrd]
  have hmap (a b : F) (uD : D.Carrierˣ) (uG : GL (Fin 2) F) (huD : uD.val = a • 1 + b • δ.val)
      (huG : uG.val = a • 1 + b • γ.val) : e.toMulEquiv (D.diagEmb uD) = h₀⁻¹ * diagEmb uG * h₀ := by
    apply Units.ext; refine Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun v ↦ ?_
    change (Matrix.GeneralLinearGroup.map (New.evalAt v) (e.toMulEquiv (D.diagEmb uD))).val i j =
      (Matrix.GeneralLinearGroup.map (New.evalAt v) (h₀⁻¹ * diagEmb uG * h₀)).val i j
    rw [e.map_evalAt v (D.diagEmb uD)]; let f_v := algebraMap F (New.LocField v)
    have hq_loc (q : D.Carrierˣ) :
        ((D.evalAt v (D.diagEmb q) : (D.atFinPlace v)ˣ) : D.atFinPlace v) = quatMap f_v q.val :=
      QuaternionAlgebra.ext (FiniteAdeleRing.algebraMap_apply (𝓞 F) F _ v)
        (FiniteAdeleRing.algebraMap_apply (𝓞 F) F _ v)
        (FiniteAdeleRing.algebraMap_apply (𝓞 F) F _ v)
        (FiniteAdeleRing.algebraMap_apply (𝓞 F) F _ v)
    have hqD : ((D.evalAt v (D.diagEmb uD) : (D.atFinPlace v)ˣ) : D.atFinPlace v) =
        f_v a • (1 : D.atFinPlace v) + f_v b • ((D.evalAt v (D.diagEmb δ) : (D.atFinPlace v)ˣ) : D.atFinPlace v) := by
      rw [hq_loc uD, hq_loc δ, huD]; ext <;> simp [quatMap]
    let hv0 := Matrix.GeneralLinearGroup.map (New.evalAt v) h₀
    let G_v := (Matrix.GeneralLinearGroup.map (New.evalAt v) (diagEmb γ)).val
    have hsplit_δ : (e.localSplit v) ((D.evalAt v (D.diagEmb δ) : (D.atFinPlace v)ˣ) : D.atFinPlace v) =
        hv0.inv * G_v * hv0.val := by
      change (Units.map (e.localSplit v).toMonoidHom (D.evalAt v (D.diagEmb δ))).val = _
      rw [← e.map_evalAt v (D.diagEmb δ), hh₀]; rfl
    have hmap_eq (M : Matrix (Fin 2) (Fin 2) F) :
        M.map f_v = (M.map (algebraMap F 𝔸ᶠ[𝓞 F, F])).map (New.evalAt v) :=
      Matrix.ext fun i' j' ↦ (FiniteAdeleRing.algebraMap_apply (𝓞 F) F (M i' j') v).symm
    have h_R : (Matrix.GeneralLinearGroup.map (New.evalAt v) (h₀⁻¹ * diagEmb uG * h₀)).val =
        hv0.inv * (f_v a • 1 + f_v b • G_v) * hv0.val := by
      have huG_v : (Matrix.GeneralLinearGroup.map (New.evalAt v) (diagEmb uG)).val = f_v a • 1 + f_v b • G_v := by
        change (uG.val.map (algebraMap F 𝔸ᶠ[𝓞 F, F])).map (New.evalAt v) =
          f_v a • 1 + f_v b • (γ.val.map (algebraMap F 𝔸ᶠ[𝓞 F, F])).map (New.evalAt v)
        rw [← hmap_eq uG.val, ← hmap_eq γ.val, huG]; ext i' j'; simp [Matrix.one_apply]; split_ifs <;> simp
      change hv0.inv * (Matrix.GeneralLinearGroup.map (New.evalAt v) (diagEmb uG)).val * hv0.val = _; rw [huG_v]
    change ((e.localSplit v) ((D.evalAt v (D.diagEmb uD) : (D.atFinPlace v)ˣ) : D.atFinPlace v)) i j = _
    rw [hqD, map_add, map_smul, map_smul, map_one, hsplit_δ, h_R]
    have hmat : f_v a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) + f_v b • (hv0.inv * G_v * hv0.val) =
        hv0.inv * (f_v a • 1 + f_v b • G_v) * hv0.val := by
      calc f_v a • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) + f_v b • (hv0.inv * G_v * hv0.val)
          = f_v a • (hv0.inv * 1 * hv0.val) + f_v b • (hv0.inv * G_v * hv0.val) := by rw [mul_one, hv0.inv_val]
        _ = hv0.inv * (f_v a • 1 + f_v b • G_v) * hv0.val := by simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [hmat]
  have hD_inj : Function.Injective D.diagEmb := fun x y h ↦ Units.ext (by
    have h' : (D.diagEmb x : D.AdelicRing) = (D.diagEmb y : D.AdelicRing) := congrArg Units.val h
    have hinj := algebraMap_finAdele_injective (F := F)
    exact QuaternionAlgebra.ext
      (hinj (by simpa [QuatAlg.diagEmb, quatMap] using congrArg QuaternionAlgebra.re h'))
      (hinj (by simpa [QuatAlg.diagEmb, quatMap] using congrArg QuaternionAlgebra.imI h'))
      (hinj (by simpa [QuatAlg.diagEmb, quatMap] using congrArg QuaternionAlgebra.imJ h'))
      (hinj (by simpa [QuatAlg.diagEmb, quatMap] using congrArg QuaternionAlgebra.imK h')))
  have hG_inj : Function.Injective (diagEmb (F := F)) := fun x y h ↦ Units.ext (Matrix.ext fun i j ↦
    algebraMap_finAdele_injective (F := F) (by
      simpa [diagEmb] using congrFun (congrFun (congrArg (fun u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦
        (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) h) i) j))
  let mkG (t : elemCentralizer δ) : GL (Fin 2) F :=
    let hsp := quat_centralizer_span D hnc t.2
    have hnd : D.nrd t.1.val ≠ 0 := fun h0 ↦ by
      have h1 : D.nrd (1 : D.Carrier) = 1 := map_one D.nrd
      rw [← t.1.val_inv, map_mul, h0, zero_mul] at h1; exact one_ne_zero h1.symm
    Matrix.GeneralLinearGroup.mk'' (hsp.choose • 1 + hsp.choose_spec.choose • γ.val)
      (isUnit_iff_ne_zero.mpr (by rw [hnrd_eq, ← hsp.choose_spec.choose_spec]; exact hnd))
  have hmkG_conj (t : elemCentralizer δ) : e.toMulEquiv (D.diagEmb t.1) = h₀⁻¹ * diagEmb (mkG t) * h₀ :=
    let hsp := quat_centralizer_span D hnc t.2
    hmap hsp.choose hsp.choose_spec.choose t.1 (mkG t) hsp.choose_spec.choose_spec rfl
  have hmkG_mem (t : elemCentralizer δ) : mkG t ∈ elemCentralizer γ := hG_inj (by
    have h := congrArg (fun x ↦ h₀ * e.toMulEquiv (D.diagEmb x) * h₀⁻¹) (t.2 : t.1 * δ = δ * t.1)
    simp only [map_mul, hmkG_conj, hh₀] at h; simpa [mul_assoc, map_mul] using h)
  let θ_hom : elemCentralizer δ →* elemCentralizer γ :=
    { toFun t := ⟨mkG t, hmkG_mem t⟩
      map_one' := Subtype.ext (hG_inj (mul_left_cancel (a := h₀⁻¹) (mul_right_cancel (b := h₀)
        (by have h := hmkG_conj 1; simp only [OneMemClass.coe_one, map_one] at h ⊢; rw [← h]; group))))
      map_mul' t₁ t₂ := Subtype.ext (hG_inj (mul_left_cancel (a := h₀⁻¹) (mul_right_cancel (b := h₀)
        (by have h1 := hmkG_conj (t₁ * t₂); have h2 := hmkG_conj t₁; have h3 := hmkG_conj t₂
            simp only [Subgroup.coe_mul, map_mul] at h1 ⊢; rw [h2, h3] at h1; rw [← h1]; group)))) }
  have hmkG_inj : Function.Injective mkG := fun t₁ t₂ h ↦ Subtype.ext (hD_inj (e.toMulEquiv.injective
    (by rw [hmkG_conj t₁, hmkG_conj t₂, h])))
  let θ : elemCentralizer δ ≃* elemCentralizer γ :=
    MulEquiv.ofBijective θ_hom ⟨fun _ _ h ↦ hmkG_inj (congrArg Subtype.val h), fun s ↦ by
      obtain ⟨a, b, hs⟩ := gl2_centralizer_span hγ s.2
      have hns : D.nrd (a • (1 : D.Carrier) + b • δ.val) ≠ 0 := by rw [← hnrd_eq, ← hs]; exact s.1.det.ne_zero
      have hmul_star : (a • (1 : D.Carrier) + b • δ.val) * star (a • (1 : D.Carrier) + b • δ.val) =
          (D.nrd (a • 1 + b • δ.val)) • 1 := by ext <;> simp [QuatAlg.nrd, quatNrd] <;> ring
      have hstar_mul : star (a • (1 : D.Carrier) + b • δ.val) * (a • (1 : D.Carrier) + b • δ.val) =
          (D.nrd (a • 1 + b • δ.val)) • 1 := by ext <;> simp [QuatAlg.nrd, quatNrd] <;> ring
      let t₀ : D.Carrierˣ := ⟨a • 1 + b • δ.val, (D.nrd (a • 1 + b • δ.val))⁻¹ • star (a • 1 + b • δ.val),
        by rw [Algebra.mul_smul_comm, hmul_star, smul_smul, inv_mul_cancel₀ hns, one_smul],
        by rw [Algebra.smul_mul_assoc, hstar_mul, smul_smul, inv_mul_cancel₀ hns, one_smul]⟩
      have ht₀ : t₀ ∈ elemCentralizer δ := Units.ext (by
        change (a • 1 + b • δ.val) * δ.val = δ.val * (a • 1 + b • δ.val)
        simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one])
      refine ⟨⟨t₀, ht₀⟩, Subtype.ext (hG_inj (mul_left_cancel (a := h₀⁻¹) (mul_right_cancel (b := h₀)
        (by change h₀⁻¹ * diagEmb (mkG ⟨t₀, ht₀⟩) * h₀ = h₀⁻¹ * diagEmb s.1 * h₀
            rw [← hmkG_conj ⟨t₀, ht₀⟩, ← hmap a b t₀ s.1 rfl hs]))))⟩⟩
  have hθ_Z (t : elemCentralizer δ) : t.1 ∈ Z_D ↔ (θ t).1 ∈ Z_G := by
    let hsp := quat_centralizer_span D hnc t.2
    let a := hsp.choose; let b := hsp.choose_spec.choose
    have htv : t.1.val = a • 1 + b • δ.val := hsp.choose_spec.choose_spec
    have hgv : ((θ t).1 : Matrix (Fin 2) (Fin 2) F) = a • 1 + b • γ.val := rfl
    constructor
    · rintro ⟨⟨c, hc⟩, htK⟩
      have hb0 : b = 0 := by
        by_contra hb
        have hce : (c : F) • (1 : D.Carrier) = a • 1 + b • δ.val := by
          rw [← htv, ← hc]; exact (Algebra.algebraMap_eq_smul_one (c : F)).symm
        have h1 : b • δ.val = ((c : F) - a) • (1 : D.Carrier) := by rw [sub_smul]; exact eq_sub_of_add_eq' hce.symm
        have hδ : δ.val = (((c : F) - a) / b) • (1 : D.Carrier) := by
          rw [show δ.val = b⁻¹ • (b • δ.val) by rw [smul_smul, inv_mul_cancel₀ hb, one_smul], h1, smul_smul, div_eq_inv_mul]
        exact hnc ⟨Units.mk0 (((c : F) - a) / b) (fun h0 ↦ δ.ne_zero (by rw [hδ, h0, zero_smul])),
          Units.ext ((Algebra.algebraMap_eq_smul_one (((c : F) - a) / b)).trans hδ.symm)⟩
      have ha : a = c := by
        have hre := congrArg QuaternionAlgebra.re htv; rw [← hc] at hre
        simpa [QuatAlg.centerUnitsHom, hb0] using hre.symm
      rw [show (θ t).1 = Matrix.GeneralLinearGroup.scalar (Fin 2) c from Units.ext (by
        rw [hgv, hb0, ha, zero_smul, add_zero, Matrix.smul_one_eq_diagonal]; rfl)]
      exact (adelicSplitIso_centerUnitsIn_iff D e 𝔫 c).mp ⟨⟨c, rfl⟩, hc ▸ htK⟩
    · rintro ⟨⟨c, hc⟩, hgK⟩
      have hb0 : b = 0 := by
        have h10 := congrFun (congrFun hgv 1) 0; rw [← hc] at h10
        simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply,
          Fin.reduceEq, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          mul_zero, zero_add] at h10
        exact (mul_eq_zero.mp h10.symm).resolve_right (gl2_one_zero_ne_zero hγ)
      have ha : a = c := by
        have h00 := congrFun (congrFun hgv 0) 0; rw [← hc] at h00; simpa [hb0] using h00.symm
      rw [show t.1 = D.centerUnitsHom c from Units.ext (by
        rw [htv, hb0, ha, zero_smul, add_zero]; exact (Algebra.algebraMap_eq_smul_one (c : F)).symm)]
      exact (adelicSplitIso_centerUnitsIn_iff D e 𝔫 c).mpr ⟨⟨c, rfl⟩, hc ▸ hgK⟩
  exact ⟨h₀, θ, hh₀, hmkG_conj, hθ_Z⟩

lemma finite_gl2_toroidal_stab (𝔫 : (Ideal (𝓞 F))⁰) {γ : GL (Fin 2) F}
    (hγ : IsTotallyImaginaryElliptic γ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    Finite (↥(elemCentralizer γ ⊓ ((K1 𝔫).map (MulAut.conj g).toMonoidHom).comap diagEmb) ⧸
      (gl2CenterUnitsIn 𝔫).subgroupOf _) := by
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  let PT := PTGroup F 𝔫 γ; let E := SignVec F
  let q₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫 := QuotientGroup.mk g
  obtain ⟨hs₀, hq₀⟩ := decompOf_spec P 𝔫 ((1 : E), q₀)
  let c := (decompOf P 𝔫 ((1 : E), q₀)).1; let s₀ := (decompOf P 𝔫 ((1 : E), q₀)).2.1
  let γ₁ : GL2Plus F := ⟨s₀⁻¹ * γ * s₀,
    isTotallyImaginaryElliptic_mem_GL2Plus (isTotallyImaginaryElliptic_conj hγ s₀)⟩
  have hγ₁_ell : IsTotallyImaginaryElliptic (QuotientGroup.mk γ₁ : GL2PlusQuot 𝔫).out.1 := by
    obtain ⟨⟨α, hα⟩, _⟩ := Subgroup.mem_subgroupOf.mp
      (QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk γ₁ : GL2PlusQuot 𝔫)))
    have hcomm0 : γ₁.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) α =
        Matrix.GeneralLinearGroup.scalar (Fin 2) α * γ₁.1 :=
      Units.ext (Matrix.ext fun i j ↦ by
        simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
    have hcomm : γ₁.1 * (Matrix.GeneralLinearGroup.scalar (Fin 2) α)⁻¹ =
        (Matrix.GeneralLinearGroup.scalar (Fin 2) α)⁻¹ * γ₁.1 := by
      refine eq_inv_mul_iff_mul_eq.mpr ?_
      calc Matrix.GeneralLinearGroup.scalar (Fin 2) α * (γ₁.1 * (Matrix.GeneralLinearGroup.scalar (Fin 2) α)⁻¹)
          = (Matrix.GeneralLinearGroup.scalar (Fin 2) α * γ₁.1) *
              (Matrix.GeneralLinearGroup.scalar (Fin 2) α)⁻¹ := (mul_assoc _ _ _).symm
        _ = (γ₁.1 * Matrix.GeneralLinearGroup.scalar (Fin 2) α) *
              (Matrix.GeneralLinearGroup.scalar (Fin 2) α)⁻¹ := by rw [hcomm0]
        _ = γ₁.1 := by rw [mul_assoc, mul_inv_cancel, mul_one]
    have h1 : (QuotientGroup.mk γ₁ : GL2PlusQuot 𝔫).out.1⁻¹ * γ₁.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) α :=
      hα.symm
    rw [show (QuotientGroup.mk γ₁ : GL2PlusQuot 𝔫).out.1 =
        Matrix.GeneralLinearGroup.scalar (Fin 2) α⁻¹ * γ₁.1 by
      rw [map_inv, ← hcomm, ← h1]; group]
    exact isTotallyImaginaryElliptic_scalar_mul (isTotallyImaginaryElliptic_conj hγ s₀) α⁻¹
  have _ := finite_projGamma_elliptic_stabilizer P 𝔫 c (QuotientGroup.mk γ₁) hγ₁_ell
  have h_pair_fin : Finite (MulAction.stabilizer PT ((1 : E), q₀)) :=
    Nat.finite_of_card_ne_zero (by rw [← stabilizer_PT_pair_card P 𝔫 hγ hs₀ hq₀]; exact Nat.card_pos.ne')
  let H := MulAction.stabilizer PT q₀
  let K_H := ((detSignPT 𝔫 γ).comp H.subtype).ker
  have hK_fin : Finite K_H := Finite.of_injective (fun k : K_H ↦ (⟨k.1.1, by
    rw [MulAction.mem_stabilizer_iff, Prod.smul_mk]
    exact Prod.ext (by change detSignPT 𝔫 γ k.1.1 * 1 = 1
                       rw [show detSignPT 𝔫 γ k.1.1 = 1 from k.2, one_mul]) k.1.2⟩ :
      MulAction.stabilizer PT ((1 : E), q₀)))
    (fun a b h ↦ by rcases a with ⟨⟨a, _⟩, _⟩; rcases b with ⟨⟨b, _⟩, _⟩; cases congrArg Subtype.val h; rfl)
  have hQ_fin : Finite (H ⧸ K_H) := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange _).symm.toEquiv
  have hH_fin : Finite H := Nat.finite_of_card_ne_zero (by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K_H]; exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
  let S_P := gl2ProjCentralizer 𝔫 γ ⊓ ((K1 𝔫).map (MulAut.conj g).toMonoidHom).comap diagEmb
  have hSP_fin : Finite (S_P ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf S_P) := Nat.finite_of_card_ne_zero (by
    change gl2EllStabCard 𝔫 γ g ≠ 0; rw [← stabilizer_PT_coset_card g]; exact Nat.card_pos.ne')
  let S_T := elemCentralizer γ ⊓ ((K1 𝔫).map (MulAut.conj g).toMonoidHom).comap diagEmb
  let i : S_T →* S_P := Subgroup.inclusion fun s hs ↦
    ⟨by show s * γ * s⁻¹ * γ⁻¹ ∈ gl2CenterUnitsIn 𝔫; rw [show s * γ = γ * s from hs.1]; simp, hs.2⟩
  have hi_compat : ∀ a b : S_T, (QuotientGroup.leftRel ((gl2CenterUnitsIn 𝔫).subgroupOf S_T)) a b →
      (QuotientGroup.leftRel ((gl2CenterUnitsIn 𝔫).subgroupOf S_P)) (i a) (i b) := by
    intro a b h
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at h ⊢
    exact h
  exact Finite.of_injective (Quotient.map' i hi_compat) fun a b h ↦ by
    induction a using Quotient.inductionOn' with | h s₁ =>
    induction b using Quotient.inductionOn' with | h s₂ =>
    have hq : (QuotientGroup.mk (i s₁) : S_P ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf S_P) = QuotientGroup.mk (i s₂) := h
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at hq
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
    exact hq

lemma finite_gl2_ell_support (𝔫 : (Ideal (𝓞 F))⁰) {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (hφ : IsGL2TestFn (K1 𝔫) φ) (c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫))
    (hc' : IsTotallyImaginaryElliptic c'.out.out) :
    Set.Finite {q : Quotient (gl2EllDoubleCosetSetoid 𝔫 c'.out.out) |
      φ (q.out⁻¹ * diagEmb c'.out.out * q.out) ≠ 0} := by
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  let γ₀ := c'.out.out; let PT := PTGroup F 𝔫 γ₀; let E := SignVec F
  let G_K := GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫
  let e_orb := ellOrbEquiv P 𝔫 hc'; let e_G := ellDoubleCosetEquiv 𝔫 γ₀
  have h_ell_of_target : ∀ p : EllTarget P 𝔫 c', IsTotallyImaginaryElliptic p.2.1.out.out.1 := fun ⟨c, ⟨o, ho⟩⟩ ↦ by
    obtain ⟨sh, hsh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (ho.trans c'.out_eq'.symm))
    obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective sh
    obtain ⟨⟨α, hα⟩, _⟩ := QuotientGroup.eq.mp (by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs, QuotientGroup.out_eq', ← hsh]; group :
      (QuotientGroup.mk (s⁻¹ * γ₀ * s) : GL (Fin 2) F ⧸ gl2CenterUnitsIn 𝔫) = QuotientGroup.mk o.out.out.1)
    have hcomm : (s⁻¹ * γ₀ * s) * Matrix.GeneralLinearGroup.scalar (Fin 2) α =
        Matrix.GeneralLinearGroup.scalar (Fin 2) α * (s⁻¹ * γ₀ * s) :=
      Units.ext (Matrix.ext fun i j ↦ by simp [Matrix.GeneralLinearGroup.coe_scalar, mul_comm])
    rw [show o.out.out.1 = Matrix.GeneralLinearGroup.scalar (Fin 2) α * (s⁻¹ * γ₀ * s) by
      rw [← hcomm, hα]; group]
    exact isTotallyImaginaryElliptic_scalar_mul (isTotallyImaginaryElliptic_conj hc' s) α
  have hfin_target : Set.Finite {p : EllTarget P 𝔫 c' |
      φ ((componentRep P p.1)⁻¹ * diagEmb p.2.1.out.out.1 * componentRep P p.1) ≠ 0} := by
    have : Finite (NarrowClassGroup F) := NarrowClassGroup.instFinite
    rw [show {p : EllTarget P 𝔫 c' |
          φ ((componentRep P p.1)⁻¹ * diagEmb p.2.1.out.out.1 * componentRep P p.1) ≠ 0} =
        ⋃ c : NarrowClassGroup F, Sigma.mk c ''
          {o | φ ((componentRep P c)⁻¹ * diagEmb o.1.out.out.1 * componentRep P c) ≠ 0} by
      ext ⟨c, o⟩; exact ⟨fun h ↦ Set.mem_iUnion.mpr ⟨c, o, h, rfl⟩,
        fun h ↦ by obtain ⟨c₁, ⟨o₁, ho₁, hce⟩⟩ := Set.mem_iUnion.mp h; cases hce; exact ho₁⟩]
    exact Set.finite_iUnion fun c ↦ (((finite_elliptic_orbits_support P 𝔫 hφ c).preimage
      Subtype.coe_injective.injOn).subset fun o ho ↦ ⟨h_ell_of_target ⟨c, o⟩, ho⟩).image _
  let π : MulAction.orbitRel.Quotient PT (E × G_K) → MulAction.orbitRel.Quotient PT G_K :=
    Quotient.map' Prod.snd fun _ _ ⟨t, ht⟩ ↦ ⟨t, by simpa using congrArg Prod.snd ht⟩
  let f_inj : Quotient (gl2EllDoubleCosetSetoid 𝔫 γ₀) → EllTarget P 𝔫 c' := fun q_dc ↦
    e_orb (Quotient.mk _ ((1 : E), (e_G.symm q_dc).out))
  have hinj : Function.Injective f_inj := fun q₁ q₂ h ↦ e_G.symm.injective <| by
    have h' := congrArg π (e_orb.injective h)
    exact (Quotient.out_eq (e_G.symm q₁)).symm.trans (h'.trans (Quotient.out_eq (e_G.symm q₂)))
  refine (hfin_target.preimage hinj.injOn).subset fun q_dc hq_dc ↦ ?_
  let o_G := e_G.symm q_dc
  let x := Quotient.mk (MulAction.orbitRel PT (E × G_K)) ((1 : E), o_G.out)
  have hrel_dc : (gl2EllDoubleCosetSetoid 𝔫 γ₀).r o_G.out.out q_dc.out := by
    have heq : e_G o_G = Quotient.mk _ o_G.out.out := by
      conv_lhs => rw [← Quotient.out_eq o_G]
      dsimp only [e_G, ellDoubleCosetEquiv, Equiv.ofBijective]; rfl
    exact Quotient.exact (heq.symm.trans (by rw [e_G.apply_symm_apply, Quotient.out_eq]))
  have hB_oG : φ (o_G.out.out⁻¹ * diagEmb γ₀ * o_G.out.out) ≠ 0 :=
    (gl2EllDoubleCoset_inv 𝔫 hφ hrel_dc).1.symm ▸ hq_dc
  obtain ⟨t, ht⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact (Quotient.out_eq x))
  have hB_x : φ (x.out.2.out⁻¹ * diagEmb γ₀ * x.out.2.out) = φ (o_G.out.out⁻¹ * diagEmb γ₀ * o_G.out.out) := by
    rw [← ht, Prod.smul_mk]
    induction t using QuotientGroup.induction_on with | H t =>
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) (diagEmb t.1 * o_G.out.out)
    have hqt : (QuotientGroup.mk t : PT) • o_G.out = QuotientGroup.mk (diagEmb t.1 * o_G.out.out) := by
      dsimp only [PT, G_K] at *
      conv_lhs => rw [← QuotientGroup.out_eq' o_G.out]
      rfl
    exact (gl2EllDoubleCoset_inv 𝔫 hφ ⟨t, k₀, by rw [hqt, hk₀]⟩).1
  have heq : e_orb x = ellOrbΦ₀ P 𝔫 hc' x.out := ellOrbEquiv_out P 𝔫 hc' x
  have h1 := decompOf_spec P 𝔫 x.out; rcases hd : decompOf P 𝔫 x.out with ⟨c, s, u⟩
  rw [hd] at h1; dsimp only at h1; obtain ⟨_, hq⟩ := h1
  let γ₁ : GL2Plus F := ⟨s⁻¹ * γ₀ * s,
    isTotallyImaginaryElliptic_mem_GL2Plus (isTotallyImaginaryElliptic_conj hc' s)⟩
  have heq2 : e_orb x = ellMkOrb P 𝔫 hc' c s := by rw [heq]; dsimp [ellOrbΦ₀]; rw [hd]
  have hc_eq : (e_orb x).1 = c := congrArg Sigma.fst heq2
  have ho_eq : hc_eq ▸ (e_orb x).2.1 = Quotient.mk _ (QuotientGroup.mk γ₁) := ellTarget_snd_eq heq2 hc_eq
  change φ ((componentRep P (e_orb x).1)⁻¹ * diagEmb (e_orb x).2.1.out.out.1 * componentRep P (e_orb x).1) ≠ 0
  generalize e_orb x = tgt at hc_eq ho_eq ⊢; rcases tgt with ⟨c'', ⟨o', ho'⟩⟩
  dsimp only at hc_eq ho_eq ⊢; subst hc_eq
  obtain ⟨δ, a, ha, hout⟩ := orbit_out_rep P 𝔫 c'' γ₁ o' ho_eq
  rw [hout]; obtain ⟨v, hv, hv_eq⟩ := δ.2.2
  have hv' : (componentRep P c'')⁻¹ * diagEmb δ.1 * componentRep P c'' = v := by
    have h1' : componentRep P c'' * v * (componentRep P c'')⁻¹ = diagEmb δ.1 := hv_eq; rw [← h1']; group
  have ha_comm : ∀ y : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], diagEmb a * y = y * diagEmb a := by
    obtain ⟨α, rfl⟩ := ha.1; intro y; apply Units.ext; ext i j
    simp [diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  rw [show (componentRep P c'')⁻¹ * diagEmb (δ.1 * γ₁.1 * δ.1⁻¹ * a) * componentRep P c'' =
      v * (u.1 * (x.out.2.out⁻¹ * diagEmb γ₀ * x.out.2.out) * u.1⁻¹) * v⁻¹ * diagEmb a by
    simp only [map_mul, map_inv, γ₁, ← hq]; rw [← hv']; simp only [mul_assoc, ha_comm]; group]
  rw [hφ.2.1 _ ha.2, hφ.2.1 v⁻¹ ((K1 𝔫).inv_mem hv), hφ.1 v hv,
    hφ.2.1 u.1⁻¹ ((K1 𝔫).inv_mem u.2), hφ.1 u.1 u.2, hB_x]
  exact hB_oG


end Lib.HilbertGalois
