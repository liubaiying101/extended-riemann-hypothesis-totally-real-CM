module

public import Lib.BrumerStark.RitterWeiss.MinusPlacesLattice
import Mathlib.Tactic.Lemma

/-!
# Minus Part of the Finite Place Lattice as a Product of Cyclic Modules (DK §6.2, eq. (83))

Proves `baseChange_finPlaces_equiv_pi`: over `R = ℤ_ℓ[G]⁻` the base change of the permutation
module on the places of `H` above `S` decomposes orbitwise as `∏_{v ∈ S} R / (g - 1 : g ∈ G_{w_v})`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Pointwise

namespace Lib.BrumerStark.RitterWeiss

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

lemma baseChange_finPlaces_equiv_pi (S : Finset (HeightOneSpectrum (𝓞 F)))
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal }) :
    ∃ e : (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
          ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
            (S : Set (HeightOneSpectrum (𝓞 F))))).asModule) ≃ₗ[ellMinusGroupRing F H ℓ]
        (∀ v : S, placeQuotientModule ℓ F H (wFin v.1).1),
      ∀ (v : S) (w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
          (S : Set (HeightOneSpectrum (𝓞 F))))),
        w.1 = (wFin v.1).1 →
        e ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ
          ((Representation.ofMulAction ℤ (H ≃ₐ[F] H)
            ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
              (S : Set (HeightOneSpectrum (𝓞 F))))).asModuleEquiv.symm
                (MonoidAlgebra.single w (1 : ℤ)))) v =
          Ideal.Quotient.mk (decompAugIdeal ℓ F H (wFin v.1).1) 1 ∧
          ∀ v' : S, v' ≠ v →
            e ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ
              ((Representation.ofMulAction ℤ (H ≃ₐ[F] H)
                ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
                  (S : Set (HeightOneSpectrum (𝓞 F))))).asModuleEquiv.symm
                    (MonoidAlgebra.single w (1 : ℤ)))) v' = 0 := by
  classical
  let mkQ (v : S) := Ideal.Quotient.mk (decompAugIdeal ℓ F H (wFin v.1).1)
  have hmkQ_eq (v : S) {g₁ g₂ : H ≃ₐ[F] H}
      (hg : g₁ • (wFin v.1).1.asIdeal = g₂ • (wFin v.1).1.asIdeal) :
      mkQ v (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
          (MonoidAlgebra.single g₁ 1)) =
        mkQ v (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
          (MonoidAlgebra.single g₂ 1)) := by
    have hstab : g₁⁻¹ * g₂ ∈ MulAction.stabilizer (H ≃ₐ[F] H) (wFin v.1).1.asIdeal := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hg]
    have hmem : algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
          (MonoidAlgebra.single (g₁⁻¹ * g₂) (1 : ℤ)) - 1 ∈
        decompAugIdeal ℓ F H (wFin v.1).1 :=
      Ideal.subset_span ⟨⟨g₁⁻¹ * g₂, hstab⟩, rfl⟩
    have hmul : algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
          (MonoidAlgebra.single g₂ (1 : ℤ)) -
        algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
          (MonoidAlgebra.single g₁ (1 : ℤ)) =
        algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
          (MonoidAlgebra.single g₁ (1 : ℤ)) *
          (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
            (MonoidAlgebra.single (g₁⁻¹ * g₂) (1 : ℤ)) - 1) := by
      rw [mul_sub, mul_one, ← map_mul, MonoidAlgebra.single_mul_single, one_mul,
        mul_inv_cancel_left]
    rw [eq_comm, ← sub_eq_zero, ← map_sub, hmul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ hmem
  have hex_g (v : S)
      (w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))))
      (hw : w.1.under (𝓞 F) = v.1) :
      ∃ g : H ≃ₐ[F] H, g • (wFin v.1).1.asIdeal = w.1.asIdeal := by
    have := (wFin v.1).2
    have : w.1.asIdeal.LiesOver v.1.asIdeal := by
      rw [← hw]; exact HeightOneSpectrum.liesOver_under (𝓞 F) (𝓞 H) w.1
    exact Ideal.exists_smul_eq_of_isGaloisGroup v.1.asIdeal (wFin v.1).1.asIdeal w.1.asIdeal
      (H ≃ₐ[F] H)
  let pt (v : S)
      (w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F))))) :
      placeQuotientModule ℓ F H (wFin v.1).1 :=
    if hw : w.1.under (𝓞 F) = v.1 then
      mkQ v (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
        (MonoidAlgebra.single (Classical.choose (hex_g v w hw)) 1))
    else 0
  have hpt_eq (v : S)
      (w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))))
      (g : H ≃ₐ[F] H) (hg : g • (wFin v.1).1.asIdeal = w.1.asIdeal) :
      pt v w = mkQ v (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
        (MonoidAlgebra.single g 1)) := by
    have hw : w.1.under (𝓞 F) = v.1 := by
      apply HeightOneSpectrum.ext
      rw [HeightOneSpectrum.under_asIdeal, ← hg, Ideal.under_smul]
      exact (wFin v.1).2.over.symm
    simp only [pt, hw, ↓reduceDIte]
    exact hmkQ_eq v ((Classical.choose_spec (hex_g v w hw)).trans hg.symm)
  have hpt_ne (v : S)
      (w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (S : Set (HeightOneSpectrum (𝓞 F)))))
      (hw : w.1.under (𝓞 F) ≠ v.1) : pt v w = 0 := by
    simp [pt, hw]
  let φZBase := (MonoidAlgebra.basis ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
    (S : Set (HeightOneSpectrum (𝓞 F)))) ℤ).constr ℤ fun w v ↦ pt v w
  let φZ : (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
        ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
          (S : Set (HeightOneSpectrum (𝓞 F))))).asModule →ₗ[ℤ]
      (∀ v : S, placeQuotientModule ℓ F H (wFin v.1).1) :=
    { toFun := fun m ↦ φZBase ((Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv m)
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun _ _ ↦ by simp only [map_zsmul, RingHom.id_apply] }
  have hφZ_single (w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
      (S : Set (HeightOneSpectrum (𝓞 F))))) :
      φZ ((Representation.ofMulAction ℤ (H ≃ₐ[F] H)
          ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
            (S : Set (HeightOneSpectrum (𝓞 F))))).asModuleEquiv.symm
          (MonoidAlgebra.single w (1 : ℤ))) = fun v ↦ pt v w := by
    dsimp only [φZ, LinearMap.coe_mk, AddHom.coe_mk]
    have hb : (MonoidAlgebra.basis ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
        (S : Set (HeightOneSpectrum (𝓞 F)))) ℤ) w = MonoidAlgebra.single w (1 : ℤ) :=
      MonoidAlgebra.basis_apply ℤ w
    rw [LinearEquiv.apply_symm_apply, ← hb, Module.Basis.constr_basis]
  have hφ_smul : ∀ (σ : H ≃ₐ[F] H) (m : (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
        ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
          (S : Set (HeightOneSpectrum (𝓞 F))))).asModule),
      φZ (MonoidAlgebra.single σ (1 : ℤ) • m) = MonoidAlgebra.single σ (1 : ℤ) • φZ m := by
    intro σ m
    let lsmulSrc := Algebra.lsmul ℤ (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
        ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
          (S : Set (HeightOneSpectrum (𝓞 F))))).asModule
      (MonoidAlgebra.single σ (1 : ℤ))
    let lsmulDst := Algebra.lsmul ℤ (MonoidAlgebra ℤ (H ≃ₐ[F] H))
      (∀ v : S, placeQuotientModule ℓ F H (wFin v.1).1)
      (MonoidAlgebra.single σ (1 : ℤ))
    have hcomp : φZ.toAddMonoidHom.comp lsmulSrc.toAddMonoidHom =
        lsmulDst.toAddMonoidHom.comp φZ.toAddMonoidHom := by
      refine ofMulAction_ext F H (φZ.toAddMonoidHom.comp lsmulSrc.toAddMonoidHom)
        (lsmulDst.toAddMonoidHom.comp φZ.toAddMonoidHom) fun w ↦ ?_
      ext v
      dsimp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, lsmulSrc, lsmulDst,
        Algebra.lsmul_coe]
      rw [smul_single_asModuleEquiv_symm, hφZ_single]
      change pt v (σ • w) = (MonoidAlgebra.single σ (1 : ℤ) • φZ _) v
      rw [hφZ_single]
      dsimp only [Pi.smul_apply]
      have hunder : (σ • w).1.under (𝓞 F) = w.1.under (𝓞 F) := by
        apply HeightOneSpectrum.ext
        rw [HeightOneSpectrum.under_asIdeal, HeightOneSpectrum.under_asIdeal,
          TauCeti.asIdeal_smul_primesAbove_ringOfIntegers, Ideal.under_smul]
      by_cases hw : w.1.under (𝓞 F) = v.1
      · obtain ⟨g, hg⟩ := hex_g v w hw
        have hσg : (σ * g) • (wFin v.1).1.asIdeal = (σ • w).1.asIdeal := by
          rw [TauCeti.asIdeal_smul_primesAbove_ringOfIntegers, mul_smul, hg]
        rw [hpt_eq v (σ • w) (σ * g) hσg, hpt_eq v w g hg,
          show MonoidAlgebra.single (σ * g) (1 : ℤ) =
            MonoidAlgebra.single σ (1 : ℤ) * MonoidAlgebra.single g (1 : ℤ) by
              simp [MonoidAlgebra.single_mul_single],
          map_mul, map_mul, Algebra.smul_def]
        rfl
      · have hσw : (σ • w).1.under (𝓞 F) ≠ v.1 := by rwa [hunder]
        rw [hpt_ne v (σ • w) hσw, hpt_ne v w hw, smul_zero]
    exact DFunLike.congr_fun hcomp m
  let φA : (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
        ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
          (S : Set (HeightOneSpectrum (𝓞 F))))).asModule →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
      (∀ v : S, placeQuotientModule ℓ F H (wFin v.1).1) :=
    { φZ with map_smul' := map_smul_monoidAlgebra φZ hφ_smul }
  let toFunBilin : ellMinusGroupRing F H ℓ →ₗ[ellMinusGroupRing F H ℓ]
      (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
        ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
          (S : Set (HeightOneSpectrum (𝓞 F))))).asModule →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
      (∀ v : S, placeQuotientModule ℓ F H (wFin v.1).1) :=
    { toFun := fun r ↦
        { toFun := fun m ↦ r • φA m
          map_add' := fun _ _ ↦ by simp only [map_add, smul_add]
          map_smul' := fun a m ↦ by
            simp only [map_smul, RingHom.id_apply]
            ext v
            simp only [Pi.smul_apply]
            exact (smul_comm a r (φA m v)).symm }
      map_add' := fun _ _ ↦ by ext; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext; simp [mul_smul] }
  let toFun := TensorProduct.AlgebraTensorModule.lift toFunBilin
  let wAbove (v : S) : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
      (S : Set (HeightOneSpectrum (𝓞 F)))) :=
    ⟨(wFin v.1).1, (HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _)
      (wFin v.1).1).2 (by
        have h : (wFin v.1).1.under (𝓞 F) = v.1 := HeightOneSpectrum.ext (wFin v.1).2.over.symm
        rw [h]; exact Finset.mem_coe.mpr v.2)⟩
  let fromOne (v : S) : placeQuotientModule ℓ F H (wFin v.1).1 →ₗ[ellMinusGroupRing F H ℓ]
      (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
          ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
            (S : Set (HeightOneSpectrum (𝓞 F))))).asModule) :=
    Submodule.liftQ (decompAugIdeal ℓ F H (wFin v.1).1)
      { toFun := fun r ↦ r ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
          ((Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv.symm
            (MonoidAlgebra.single (wAbove v) 1))
        map_add' := fun _ _ ↦ TensorProduct.add_tmul _ _ _
        map_smul' := fun _ _ ↦ (TensorProduct.smul_tmul' _ _ _).symm } (by
      intro r hr
      refine (Ideal.span_le.mpr ?_) hr
      rintro _ ⟨⟨g, hg⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change ((algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
          (MonoidAlgebra.single g (1 : ℤ)) - 1) ⊗ₜ[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        ((Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv.symm
          (MonoidAlgebra.single (wAbove v) 1))) = 0
      rw [TensorProduct.sub_tmul, sub_eq_zero,
        ← mul_one (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
          (MonoidAlgebra.single g (1 : ℤ))),
        ← Algebra.smul_def, TensorProduct.smul_tmul, smul_single_asModuleEquiv_symm]
      have hgw : g • wAbove v = wAbove v := by
        apply Subtype.ext; apply HeightOneSpectrum.ext
        rw [TauCeti.asIdeal_smul_primesAbove_ringOfIntegers]
        exact MulAction.mem_stabilizer_iff.mp hg
      rw [hgw])
  let invFun : (∀ v : S, placeQuotientModule ℓ F H (wFin v.1).1) →ₗ[ellMinusGroupRing F H ℓ]
      (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
          ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
            (S : Set (HeightOneSpectrum (𝓞 F))))).asModule) :=
    ∑ v : S, (fromOne v).comp (LinearMap.proj v)
  have hleft : ∀ z, invFun (toFun z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r m =>
      let mkR := TensorProduct.mk (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
        (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
          ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
            (S : Set (HeightOneSpectrum (𝓞 F))))).asModule r
      have htmul : (invFun.toAddMonoidHom.comp toFun.toAddMonoidHom).comp mkR.toAddMonoidHom =
          mkR.toAddMonoidHom := by
        refine ofMulAction_ext F H
          ((invFun.toAddMonoidHom.comp toFun.toAddMonoidHom).comp mkR.toAddMonoidHom)
          mkR.toAddMonoidHom fun w ↦ ?_
        dsimp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, mkR,
          TensorProduct.mk_apply]
        let v₀ : S := ⟨w.1.under (𝓞 F),
          Finset.mem_coe.mp ((HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 H) (S : Set _)
            w.1).1 w.2)⟩
        obtain ⟨g, hg⟩ := hex_g v₀ w rfl
        have hto (v : S) : toFun (r ⊗ₜ (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
              _).asModuleEquiv.symm (MonoidAlgebra.single w 1)) v =
            if v = v₀ then mkQ v (r * algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
              (ellMinusGroupRing F H ℓ) (MonoidAlgebra.single g 1)) else 0 := by
          simp only [toFun, TensorProduct.AlgebraTensorModule.lift_tmul, toFunBilin,
            LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply]
          change r • φZ ((Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv.symm
              (MonoidAlgebra.single w 1)) v = _
          rw [hφZ_single]
          dsimp only
          by_cases hv : v = v₀
          · subst hv; simp only [↓reduceIte, hpt_eq v₀ w g hg]
            change r • mkQ v₀ _ = _
            rw [Algebra.smul_def,
              show algebraMap (ellMinusGroupRing F H ℓ)
                  (placeQuotientModule ℓ F H (wFin v₀.1).1) r = mkQ v₀ r from rfl,
              ← map_mul]
          · simp only [hv, ↓reduceIte, hpt_ne v w (fun h ↦ hv (Subtype.ext h.symm)), smul_zero]
        simp only [invFun, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, hto]
        rw [Finset.sum_eq_single v₀]
        · simp only [↓reduceIte]
          change fromOne v₀ (Submodule.Quotient.mk _) = _
          simp only [fromOne, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul,
            smul_single_asModuleEquiv_symm]
          have hgw : g • wAbove v₀ = w := by
            apply Subtype.ext; apply HeightOneSpectrum.ext
            rw [TauCeti.asIdeal_smul_primesAbove_ringOfIntegers]; exact hg
          rw [hgw]
        · intro v _ hv; simp only [hv, ↓reduceIte, map_zero]
        · intro hv; exact absurd (Finset.mem_univ v₀) hv
      exact DFunLike.congr_fun htmul m
    | add x y hx hy => simp only [map_add, hx, hy]
  have hright : ∀ f, toFun (invFun f) = f := by
    intro f
    ext v'
    simp only [invFun, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum,
      Finset.sum_apply]
    rw [Finset.sum_eq_single v']
    · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f v')
      rw [← hr]
      change toFun (fromOne v' (Submodule.Quotient.mk r)) v' = mkQ v' r
      simp only [fromOne, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, toFun,
        TensorProduct.AlgebraTensorModule.lift_tmul, toFunBilin, Pi.smul_apply]
      change r • φZ ((Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv.symm
          (MonoidAlgebra.single (wAbove v') 1)) v' = _
      rw [hφZ_single]
      dsimp only
      rw [hpt_eq v' (wAbove v') 1 (one_smul _ _),
        show (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ)) = 1 from MonoidAlgebra.one_def.symm,
        map_one, map_one, Algebra.smul_def, mul_one]
      rfl
    · intro v _ hvv'
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (f v)
      rw [← hr]
      change toFun (fromOne v (Submodule.Quotient.mk r)) v' = 0
      simp only [fromOne, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, toFun,
        TensorProduct.AlgebraTensorModule.lift_tmul, toFunBilin, Pi.smul_apply]
      change r • φZ ((Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv.symm
          (MonoidAlgebra.single (wAbove v) 1)) v' = 0
      rw [hφZ_single]
      dsimp only
      have hne : (wAbove v).1.under (𝓞 F) ≠ v'.1 := by
        have h : (wAbove v).1.under (𝓞 F) = v.1 :=
          HeightOneSpectrum.ext (wFin v.1).2.over.symm
        rw [h]; exact fun heq ↦ hvv' (Subtype.ext heq)
      rw [hpt_ne v' (wAbove v) hne, smul_zero]
    · intro hv'; exact absurd (Finset.mem_univ v') hv'
  let e : (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        (Representation.ofMulAction ℤ (H ≃ₐ[F] H)
          ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
            (S : Set (HeightOneSpectrum (𝓞 F))))).asModule) ≃ₗ[ellMinusGroupRing F H ℓ]
      (∀ v : S, placeQuotientModule ℓ F H (wFin v.1).1) :=
    { toFun with invFun := invFun, left_inv := hleft, right_inv := hright }
  refine ⟨e, fun v w hw ↦ ?_⟩
  have hto (v' : S) : e ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ
        (Representation.ofMulAction ℤ (H ≃ₐ[F] H) _).asModuleEquiv.symm
          (MonoidAlgebra.single w (1 : ℤ))) v' = pt v' w := by
    change toFun (1 ⊗ₜ _) v' = pt v' w
    rw [TensorProduct.AlgebraTensorModule.lift_tmul]
    change (1 : ellMinusGroupRing F H ℓ) • φZ ((Representation.ofMulAction ℤ (H ≃ₐ[F] H)
        _).asModuleEquiv.symm (MonoidAlgebra.single w 1)) v' = pt v' w
    rw [one_smul, hφZ_single]
  refine ⟨?_, fun v' hv' ↦ ?_⟩
  · rw [hto v, hpt_eq v w 1 (by rw [hw, one_smul]),
      show (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ)) = 1 from MonoidAlgebra.one_def.symm,
      map_one, map_one]
  · rw [hto v', hpt_ne v' w (fun h ↦ hv' (Subtype.ext (by
      have h1 : w.1.under (𝓞 F) = v.1 := by
        rw [hw]; exact HeightOneSpectrum.ext (wFin v.1).2.over.symm
      exact (h1.symm.trans h).symm)))]

end Lib.BrumerStark.RitterWeiss
