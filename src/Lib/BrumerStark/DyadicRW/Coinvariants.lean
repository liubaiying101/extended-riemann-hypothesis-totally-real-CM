module

public import Lib.BrumerStark.DyadicRW.ConeDef
public import Lib.BrumerStark.Interface.RitterWeissDatum
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.DyadicRW.CoinflationBridge
import Lib.BrumerStark.DyadicRW.ConeExact
import Lib.BrumerStark.DyadicRW.ConeExactInj
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Coinvariants under CM Subextensions (DKSW Lemma 4.6)

Proves that for every intermediate CM field `F ⊆ K ⊆ H` (`[IsAbelianGalois F K]`) with
`S_ram(H/F) ⊆ S`, `S ∩ T = ∅`, and `S ≠ ∅`, the `Gal(H/K)`-coinvariants of `DyadicCone F H S T C`
recover `DyadicCone F K S T C_K` and hence sit in the canonical short exact sequence

```text
0 → Cl_S^T(K) → ℤ[Gal(K/F)] ⊗_{ℤ[Gal(H/F)]} DyadicCone F H S T C → X_{K, S} → 0
```

(Dasgupta–Kakde–Silliman–Wang, Lemma 4.6; `RitterWeissDatum₂.coinvariants`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.DyadicRW

section Coinvariants

open CategoryTheory TauCeti.ClassFieldTheory
open scoped AdicCompletionExtension AdeleGaloisAction Pointwise

section Helpers
open Classical

private def coneKerLiftY (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H] [IsGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v₀ : S) : (globalSplittingModule F H).ρ.asModule →ₗ[MonoidAlgebra ℤ (GalG F H)] coneKer F H S where
  toFun y := ⟨(y, -Pi.single v₀ (splittingToGroupRing F H y)), by
    rw [LinearMap.mem_ker]; change splittingToGroupRing F H y + ∑ v' : S,
      (-Pi.single (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F H)) v₀ (splittingToGroupRing F H y)) v' = 0; simp [Pi.neg_apply, Finset.sum_neg_distrib]⟩
  map_add' y₁ y₂ := Subtype.ext <| Prod.ext rfl <| funext fun v ↦ by by_cases h : v = v₀ <;> simp [h, map_add]; abel
  map_smul' r y := Subtype.ext <| Prod.ext rfl <| funext fun v ↦ by by_cases h : v = v₀ <;> simp [h, map_smul, smul_eq_mul]

private def coneKerDiffSingle (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H] [IsGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v v₀ : S) : coneKer F H S :=
  ⟨(0, Pi.single v (1 : MonoidAlgebra ℤ (GalG F H)) - Pi.single v₀ 1), by
    rw [LinearMap.mem_ker]; change splittingToGroupRing F H 0 + ∑ v' : S, (Pi.single (M := fun _ : S ↦
      MonoidAlgebra ℤ (GalG F H)) v 1 - Pi.single (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F H)) v₀ 1) v' = 0; simp [map_zero, Finset.sum_sub_distrib]⟩

private lemma coneKer_eq_decomp (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v₀ : S) (z : coneKer F L S) :
    z = coneKerLiftY F L S v₀ z.1.1 + ∑ w ∈ Finset.univ.erase v₀, z.1.2 w • coneKerDiffSingle F L S w v₀ := by
  apply Subtype.ext; apply Prod.ext; · simp [coneKerLiftY, coneKerDiffSingle, Prod.fst_sum]
  · refine funext fun v ↦ ?_
    simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coneKerLiftY, coneKerDiffSingle, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, Pi.sub_apply]
    by_cases hv : v = v₀
    · subst hv; have hz : splittingToGroupRing F L z.1.1 + ∑ w : S, z.1.2 w = 0 := z.2; have hsum := (Finset.add_sum_erase Finset.univ z.1.2 (Finset.mem_univ v)).symm
      have hsum2 : ∑ w ∈ Finset.univ.erase v, z.1.2 w * (Pi.single (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F L)) w 1 v -
          Pi.single (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F L)) v 1 v) = -∑ w ∈ Finset.univ.erase v, z.1.2 w := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun w hw ↦ by simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hw).symm]
      rw [hsum2, Pi.single_eq_same, show z.1.2 v = -(splittingToGroupRing F L z.1.1 + ∑ w ∈ Finset.univ.erase v, z.1.2 w) from
        eq_neg_of_add_eq_zero_left (by rw [← hz, hsum]; abel)]; abel
    · simp only [Pi.single_eq_of_ne hv, neg_zero, zero_add]
      rw [Finset.sum_eq_single v (fun w _ hne ↦ by simp [Pi.single_eq_of_ne hne.symm])
        (fun hmem ↦ absurd (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩) hmem)]; simp

private def coneKerBaseChangeEquiv
    (F K H : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra F K] [Algebra K H] [Algebra F H] [IsScalarTower F K H] [IsAbelianGalois F K] [IsAbelianGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v₀ : S)
    (e : letI : Algebra (MonoidAlgebra ℤ (GalG F H)) (MonoidAlgebra ℤ (GalG F K)) := (groupRingRestrict F H K).toAlgebra
        (MonoidAlgebra ℤ (GalG F K) ⊗[MonoidAlgebra ℤ (GalG F H)]
          (globalSplittingModule F H).ρ.asModule) ≃ₗ[MonoidAlgebra ℤ (GalG F K)] (globalSplittingModule F K).ρ.asModule)
    (he_proj : ∀ y : (globalSplittingModule F H).ρ.asModule,
      letI : Algebra (MonoidAlgebra ℤ (GalG F H)) (MonoidAlgebra ℤ (GalG F K)) := (groupRingRestrict F H K).toAlgebra
      splittingToGroupRing F K (e ((1 : MonoidAlgebra ℤ (GalG F K)) ⊗ₜ y)) = groupRingRestrict F H K (splittingToGroupRing F H y)) :
    letI : Algebra (MonoidAlgebra ℤ (GalG F H)) (MonoidAlgebra ℤ (GalG F K)) := (groupRingRestrict F H K).toAlgebra
    (MonoidAlgebra ℤ (GalG F K) ⊗[MonoidAlgebra ℤ (GalG F H)] coneKer F H S) ≃ₗ[MonoidAlgebra ℤ (GalG F K)] coneKer F K S := by
  letI : Algebra (MonoidAlgebra ℤ (GalG F H)) (MonoidAlgebra ℤ (GalG F K)) := (groupRingRestrict F H K).toAlgebra
  let R_H := MonoidAlgebra ℤ (GalG F H); let R_K := MonoidAlgebra ℤ (GalG F K)
  letI : Module R_H (coneKer F K S) := Module.compHom _ (groupRingRestrict F H K)
  have : IsScalarTower R_H R_K (coneKer F K S) := ⟨fun r a m ↦ mul_smul (groupRingRestrict F H K r) a m⟩
  let fwdBase : coneKer F H S →ₗ[R_H] coneKer F K S :=
    { toFun := fun z ↦ ⟨(e (1 ⊗ₜ z.1.1), fun v ↦ groupRingRestrict F H K (z.1.2 v)), by
        rw [LinearMap.mem_ker]; change splittingToGroupRing F K (e (1 ⊗ₜ z.1.1)) + ∑ v : S, groupRingRestrict F H K (z.1.2 v) = 0
        have hz : splittingToGroupRing F H z.1.1 + ∑ v : S, z.1.2 v = 0 := z.2; rw [he_proj z.1.1, ← map_sum, ← map_add, hz, map_zero]⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext <| Prod.ext (by change e (1 ⊗ₜ[R_H] (z₁.1.1 + z₂.1.1)) = e (1 ⊗ₜ z₁.1.1) + e (1 ⊗ₜ z₂.1.1); rw [TensorProduct.tmul_add, map_add]) (funext fun v ↦ map_add _ _ _)
      map_smul' := fun r z ↦ Subtype.ext <| Prod.ext
        (by change e (1 ⊗ₜ[R_H] (r • z.1.1)) = groupRingRestrict F H K r • e (1 ⊗ₜ[R_H] z.1.1)
            rw [← TensorProduct.smul_tmul, show (r • (1 : R_K)) = groupRingRestrict F H K r • (1 : R_K) from rfl, ← TensorProduct.smul_tmul', map_smul])
        (funext fun v ↦ map_mul (groupRingRestrict F H K) r (z.1.2 v)) }
  let fwd := fwdBase.liftBaseChange R_K
  let bwd : coneKer F K S →ₗ[R_K] (R_K ⊗[R_H] coneKer F H S) :=
    { toFun := fun z ↦ (coneKerLiftY F H S v₀).baseChange R_K (e.symm z.1.1) + ∑ v ∈ Finset.univ.erase v₀, z.1.2 v • (1 ⊗ₜ coneKerDiffSingle F H S v v₀)
      map_add' := fun z₁ z₂ ↦ by change (coneKerLiftY F H S v₀).baseChange R_K (e.symm (z₁.1.1 + z₂.1.1)) + ∑ v ∈ Finset.univ.erase v₀, (z₁.1.2 v + z₂.1.2 v) • _ = _; simp only [map_add, add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun r z ↦ by change (coneKerLiftY F H S v₀).baseChange R_K (e.symm (r • z.1.1)) + ∑ v ∈ Finset.univ.erase v₀, (r * z.1.2 v) • _ = r • (_ + _); simp only [map_smul, mul_smul, ← Finset.smul_sum, smul_add] }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext; intro z; simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, map_add, map_sum, LinearMap.coe_mk, AddHom.coe_mk]
    have hfst : ∀ t : R_K ⊗[R_H] (globalSplittingModule F H).ρ.asModule, fwd ((coneKerLiftY F H S v₀).baseChange R_K t) = coneKerLiftY F K S v₀ (e t) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul r y =>
        rw [LinearMap.baseChange_tmul, show r ⊗ₜ[R_H] (coneKerLiftY F H S v₀) y = r • (1 ⊗ₜ (coneKerLiftY F H S v₀) y) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          show r ⊗ₜ[R_H] y = r • (1 ⊗ₜ y) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul]
        dsimp only [fwd, fwdBase]; rw [LinearMap.liftBaseChange_tmul, one_smul]; apply Subtype.ext; apply Prod.ext; · rfl
        · refine funext fun v ↦ ?_; by_cases hv : v = v₀ <;> simp [coneKerLiftY, hv, map_smul]; rw [he_proj y]
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    have hdiff (w : S) : fwd ((1 : R_K) ⊗ₜ[R_H] coneKerDiffSingle F H S w v₀) = coneKerDiffSingle F K S w v₀ := by
      dsimp only [fwd, fwdBase]; rw [LinearMap.liftBaseChange_tmul, one_smul]; apply Subtype.ext; apply Prod.ext; · change e (1 ⊗ₜ 0) = 0; simp
      · refine funext fun v ↦ ?_; change groupRingRestrict F H K (Pi.single (M := fun _ : S ↦ R_H) w 1 v - Pi.single (M := fun _ : S ↦ R_H) v₀ 1 v) =
            Pi.single (M := fun _ : S ↦ R_K) w 1 v - Pi.single (M := fun _ : S ↦ R_K) v₀ 1 v
        by_cases h1 : v = w <;> by_cases h2 : v = v₀ <;> simp [Pi.single_apply, h1, h2]
    rw [hfst (e.symm z.1.1), e.apply_symm_apply, Finset.sum_congr rfl fun w _ ↦ by rw [map_smul, hdiff]]; exact (coneKer_eq_decomp F K S v₀ z).symm
  · apply LinearMap.ext; intro x; induction x using TensorProduct.inductionOn with
    | tmul r z =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [show (r ⊗ₜ[R_H] z : R_K ⊗[R_H] coneKer F H S) = r • (1 ⊗ₜ z) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul]
      congr 1; simp only [fwd, LinearMap.liftBaseChange_tmul, one_smul]
      have hde := congrArg (fun u : coneKer F H S ↦ (1 : R_K) ⊗ₜ[R_H] u) (coneKer_eq_decomp F H S v₀ z)
      rw [TensorProduct.tmul_add, TensorProduct.tmul_sum, Finset.sum_congr rfl fun w _ ↦ by
        rw [← TensorProduct.smul_tmul, show (z.1.2 w • (1 : R_K)) = groupRingRestrict F H K (z.1.2 w) • (1 : R_K) from rfl, ← TensorProduct.smul_tmul']] at hde
      change (coneKerLiftY F H S v₀).baseChange R_K (e.symm (fwdBase z).1.1) + ∑ v ∈ Finset.univ.erase v₀, (fwdBase z).1.2 v • ((1 : R_K) ⊗ₜ[R_H] coneKerDiffSingle F H S v v₀) = (1 : R_K) ⊗ₜ[R_H] z
      rw [show (fwdBase z).1.1 = e (1 ⊗ₜ z.1.1) from rfl, e.symm_apply_apply, LinearMap.baseChange_tmul]; exact hde.symm
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma coneKerBaseChangeEquiv_one_tmul (F K H : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra F K] [Algebra K H] [Algebra F H] [IsScalarTower F K H] [IsAbelianGalois F K] [IsAbelianGalois F H]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (v₀ : S) (e he_proj) (z : coneKer F H S) :
    letI : Algebra (MonoidAlgebra ℤ (GalG F H)) (MonoidAlgebra ℤ (GalG F K)) := (groupRingRestrict F H K).toAlgebra
    (coneKerBaseChangeEquiv F K H S v₀ e he_proj ((1 : MonoidAlgebra ℤ (GalG F K)) ⊗ₜ z)).1 =
      (e ((1 : MonoidAlgebra ℤ (GalG F K)) ⊗ₜ z.1.1), fun v ↦ groupRingRestrict F H K (z.1.2 v)) := by
  dsimp only [coneKerBaseChangeEquiv]; erw [LinearMap.liftBaseChange_tmul, one_smul]; rfl

private theorem ideleNormMap_mem_smoothSIdeles (F K H : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra F K] [Algebra K H] [Algebra F H] [IsScalarTower F K H] [IsAbelianGalois F K] [IsAbelianGalois F H]
    (S T : Finset (HeightOneSpectrum (𝓞 F))) (hST : Disjoint S T)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (j : smoothSIdeles F H S T) : ideleNormMap K H j.1 ∈ smoothSIdeles F K S T := by
  have : Normal K H := Normal.tower_top_of_normal F K H; have : Algebra.IsSeparable K H := Algebra.isSeparable_tower_top_of_isSeparable F K H; have : IsGalois K H := {}
  have hext_mem : ideleExtension K H (ideleNormMap K H j.1) ∈ smoothSIdeles F H S T := by
    rw [ideleExtension_ideleNormMap]; refine Subgroup.prod_mem _ fun σ _ ↦ ?_
    exact (Units.ext (by rw [Units.coe_map, MonoidHom.coe_ofClass, adeleGaloisAction_apply, coe_idele_smul, adeleGaloisAction_apply]; rfl) :
      Units.map (adeleGaloisAction K H σ) j.1 = (σ.restrictScalars F) • j.1) ▸ smul_mem_smoothSIdeles S T (σ.restrictScalars F) j.2
  refine ⟨mem_sIdeles_iff.2 fun w_K hw_K ↦ ?_, mem_ideleCongrOneSubgroup_iff.2 ⟨fun w_K hw_K ↦ ?_, fun _ hw_inf ↦ absurd hw_inf (by simp [smoothingModulusT])⟩⟩
  · obtain ⟨w_H, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 H) w_K
    have hw_eq : w_H.under (𝓞 F) = (w_H.under (𝓞 K)).under (𝓞 F) := HeightOneSpectrum.ext <| Ideal.ext fun x ↦ by
      change algebraMap (𝓞 F) (𝓞 H) x ∈ w_H.asIdeal ↔ algebraMap (𝓞 F) (𝓞 K) x ∈ Ideal.comap (algebraMap (𝓞 K) (𝓞 H)) w_H.asIdeal; rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) (𝓞 H)]
    have hv1 := mem_sIdeles_iff.1 hext_mem.1 w_H (hw_eq ▸ hw_K); rw [ideleFiniteCoord_ideleExtension, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, HeightOneSpectrum.valued_adicCompletionExtension] at hv1
    have hne0 := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w_H.asIdeal (w_H.under (𝓞 K)).ne_bot
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp (by simp : Valued.v ((w_H.under (𝓞 K)).ideleFiniteCoord (ideleNormMap K H j.1) : (w_H.under (𝓞 K)).adicCompletion K) ≠ 0)
    rw [← ha, ← WithZero.coe_pow, ← WithZero.coe_one, WithZero.coe_inj] at hv1; have hadd := congrArg Multiplicative.toAdd hv1; simp only [toAdd_pow, toAdd_one, nsmul_eq_mul] at hadd
    have ha1 : a = 1 := Multiplicative.toAdd.injective (by simpa [toAdd_one] using (mul_eq_zero.mp hadd).resolve_left (Nat.cast_ne_zero.mpr hne0)); rw [← ha, ha1, WithZero.coe_one]
  · have hdvd_ex : ∀ T' : Finset (HeightOneSpectrum (𝓞 F)), w_K.asIdeal ∣ ∏ u ∈ T', rayIdeal F K u → ∃ v ∈ T', w_K.asIdeal ∣ rayIdeal F K v := fun T' ↦ by
      induction T' using Finset.induction_on with
      | empty => intro h; simp only [Finset.prod_empty, Ideal.one_eq_top] at h; exact absurd (top_le_iff.mp (Ideal.le_of_dvd h)) w_K.isPrime.ne_top
      | insert u s hu ih => intro h; rw [Finset.prod_insert hu, Ideal.dvd_iff_le, w_K.isPrime.mul_le] at h; rcases h with h1 | h2
                            · exact ⟨u, Finset.mem_insert_self u s, Ideal.dvd_iff_le.mpr h1⟩
                            · obtain ⟨v, hv, hvd⟩ := ih (Ideal.dvd_iff_le.mpr h2); exact ⟨v, Finset.mem_insert_of_mem hv, hvd⟩
    obtain ⟨v, hvT, hdvd⟩ := hdvd_ex T hw_K
    have hlo_vK : w_K.asIdeal.LiesOver v.asIdeal := ⟨v.isMaximal.eq_of_le (Ideal.IsPrime.comap _).ne_top (Ideal.map_le_iff_le_comap.mp (Ideal.le_of_dvd hdvd))⟩
    obtain ⟨w_H, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 H) w_K
    have hlo_FH : w_H.asIdeal.LiesOver v.asIdeal := ⟨Ideal.ext fun x ↦ by
      change x ∈ v.asIdeal ↔ algebraMap (𝓞 F) (𝓞 H) x ∈ w_H.asIdeal; rw [IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) (𝓞 H)]; exact Ideal.ext_iff.mp hlo_vK.over x⟩
    have : Algebra.IsUnramifiedAt (𝓞 F) w_H.asIdeal := hS_ram v (Finset.disjoint_right.mp hST hvT) w_H.asIdeal w_H.isPrime hlo_FH
    have : IsScalarTower (v.adicCompletion F) ((w_H.under (𝓞 K)).adicCompletion K) (w_H.adicCompletion H) := IsScalarTower.of_algebraMap_eq fun a ↦ by
      simp only [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
      exact congrFun ((HeightOneSpectrum.denseRange_algebraMap F v).equalizer (HeightOneSpectrum.continuous_adicCompletionExtension F H v w_H)
        ((HeightOneSpectrum.continuous_adicCompletionExtension K H (w_H.under (𝓞 K)) w_H).comp (HeightOneSpectrum.continuous_adicCompletionExtension F K v (w_H.under (𝓞 K))))
        (funext fun x ↦ by simp only [Function.comp_apply, HeightOneSpectrum.algebraMap_adicCompletion, HeightOneSpectrum.adicCompletionExtension_coe]; rw [IsScalarTower.algebraMap_apply F K H])) a
    have : TauCeti.IsUnramified (v.adicCompletion F) (w_H.adicCompletion H) := HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt v w_H
    have hunr : TauCeti.IsUnramified ((w_H.under (𝓞 K)).adicCompletion K) (w_H.adicCompletion H) := TauCeti.IsUnramified.tower_top (v.adicCompletion F) ((w_H.under (𝓞 K)).adicCompletion K) (w_H.adicCompletion H)
    have hram1 : (w_H.under (𝓞 K)).asIdeal.ramificationIdx' w_H.asIdeal = 1 := by rw [Ideal.ramificationIdx'_eq_ramificationIdx _ w_H.asIdeal (w_H.under (𝓞 K)).ne_bot]; exact (HeightOneSpectrum.isUnramified_adicCompletion_iff (w_H.under (𝓞 K)) w_H).1 hunr
    have hmap_prod : ∀ T' : Finset (HeightOneSpectrum (𝓞 F)), Ideal.map (algebraMap (𝓞 K) (𝓞 H)) (∏ u ∈ T', rayIdeal F K u) = ∏ u ∈ T', rayIdeal F H u := fun T' ↦ by
      induction T' using Finset.induction_on with
      | empty => simp [Ideal.one_eq_top, Ideal.map_top]
      | insert u s hu ih => rw [Finset.prod_insert hu, Finset.prod_insert hu, Ideal.map_mul, ih, rayIdeal, rayIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 K) (𝓞 H)]
    have hmap_fin : Ideal.map (algebraMap (𝓞 K) (𝓞 H)) (smoothingModulusT F K T).finitePart = (smoothingModulusT F H T).finitePart := hmap_prod T
    have he_le : (smoothingModulusT F K T).exponent (w_H.under (𝓞 K)) ≤ (smoothingModulusT F H T).exponent w_H := by
      rw [← Modulus.pow_dvd_finitePart_iff_le_exponent]
      have h1 := Ideal.map_mono (f := algebraMap (𝓞 K) (𝓞 H)) (Ideal.le_of_dvd (Modulus.pow_exponent_dvd_finitePart (smoothingModulusT F K T) (w_H.under (𝓞 K))))
      rw [Ideal.map_pow, hmap_fin] at h1; exact Ideal.dvd_iff_le.mpr (h1.trans (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr (liesOver_under (𝓞 K) (𝓞 H) w_H).over.le) _))
    have hval_H := (mem_ideleCongrOneSubgroup_iff.mp hext_mem.2).1 w_H (by rw [← hmap_fin, Ideal.dvd_iff_le]; exact (Ideal.map_mono (Ideal.le_of_dvd hw_K)).trans (Ideal.map_le_iff_le_comap.mpr (liesOver_under (𝓞 K) (𝓞 H) w_H).over.le))
    rw [show (w_H.ideleFiniteCoord (ideleExtension K H (ideleNormMap K H j.1)) : w_H.adicCompletion H) - 1 =
        HeightOneSpectrum.adicCompletionExtension K H (w_H.under (𝓞 K)) w_H (((w_H.under (𝓞 K)).ideleFiniteCoord (ideleNormMap K H j.1) : (w_H.under (𝓞 K)).adicCompletion K) - 1) from by
      rw [map_sub, map_one, ideleFiniteCoord_ideleExtension, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass], HeightOneSpectrum.valued_adicCompletionExtension, hram1, pow_one] at hval_H
    exact hval_H.trans (WithZero.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr he_le)))

private theorem ideleClassToConeKer_supported_S_mem_span
    (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (C_K : DyadicPlaceChoice F K) (j_S : IdeleGroup (𝓞 K) K)
    (hinf : ∀ u : InfinitePlace K, u.ideleInfiniteCoord j_S = 1) (hfin : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 F) ∉ S → w.ideleFiniteCoord j_S = 1) :
    ideleClassToConeKer F K S ((ideleClassRep F K).ρ.asModuleEquiv.symm (Additive.ofMul (j_S : IdeleClassGroup (𝓞 K) K))) ∈
      Submodule.span (MonoidAlgebra ℤ (GalG F K)) { z | ∃ (v : S) (x : letI := (C_K.wFin v.1).2;
        (localSplittingModule (F := F) (H := K) v.1 (C_K.wFin v.1).1).V), z = localRelElem F K S C_K v x } := by
  let P_S := (HeightOneSpectrum.primesAbove_finite (𝓞 F) (𝓞 K) (Set.toFinite (S : Set _))).toFinset
  have hjS_prod : j_S = ∏ w ∈ P_S, IdeleGroup.ofAdicCompletion (𝓞 K) K w (w.ideleFiniteCoord j_S) := IdeleGroup.ext
    (fun u ↦ by rw [hinf u, map_prod]; exact (Finset.prod_eq_one fun w _ ↦ InfinitePlace.ideleInfiniteCoord_ofAdicCompletion u w _).symm)
    (fun w' ↦ by
      rw [map_prod]; by_cases hw' : w' ∈ P_S
      · rw [Finset.prod_eq_single w' (fun w _ hne ↦ HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w' hne.symm _) (fun hmem ↦ absurd hw' hmem), HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]
      · rw [hfin w' (fun hmem ↦ hw' <| (Set.Finite.mem_toFinset _).mpr ((HeightOneSpectrum.mem_primesAbove_iff _ _ _ _).mpr hmem))]
        exact (Finset.prod_eq_one fun w hw ↦ HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w' (fun h ↦ hw' (h ▸ hw)) _).symm)
  have hcls : (j_S : IdeleClassGroup (𝓞 K) K) = ∏ w ∈ P_S, ((IdeleGroup.ofAdicCompletion (𝓞 K) K w (w.ideleFiniteCoord j_S) : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K) :=
    (congrArg (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)) hjS_prod).trans (map_prod _ _ _)
  let f : HeightOneSpectrum (𝓞 K) → (ideleClassRep F K).V := fun w ↦ Additive.ofMul ((IdeleGroup.ofAdicCompletion (𝓞 K) K w (w.ideleFiniteCoord j_S) : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K)
  rw [hcls]; erw [ofMul_prod]; change ideleClassToConeKer F K S ((ideleClassRep F K).ρ.asModuleEquiv.symm (∑ w ∈ P_S, f w)) ∈ _; rw [map_sum, map_sum]; refine Submodule.sum_mem _ fun w hw ↦ ?_
  have hwS : w.under (𝓞 F) ∈ S := (HeightOneSpectrum.mem_primesAbove_iff _ _ _ _).mp ((Set.Finite.mem_toFinset _).mp hw)
  let v := w.under (𝓞 F); let w₀ := (C_K.wFin v).1; have : w₀.asIdeal.LiesOver v.asIdeal := (C_K.wFin v).2; have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w₀.asIdeal w.asIdeal (GalG F K)
  let z₀ := σ⁻¹ • IdeleGroup.ofAdicCompletion (𝓞 K) K w (w.ideleFiniteCoord j_S); let u₀ := w₀.ideleFiniteCoord z₀
  have hz₀_eq : z₀ = IdeleGroup.ofAdicCompletion (𝓞 K) K w₀ u₀ := IdeleGroup.ext
    (fun u ↦ Units.ext <| by rw [InfinitePlace.coe_ideleInfiniteCoord, coe_idele_smul, adeleGaloisAction_fst,
        show (IdeleGroup.ofAdicCompletion (𝓞 K) K w (w.ideleFiniteCoord j_S) : AdeleRing (𝓞 K) K).1 = 1 from funext fun _ ↦ by simp, map_one, Pi.one_apply, InfinitePlace.ideleInfiniteCoord_ofAdicCompletion, Units.val_one])
    (fun w' ↦ Units.ext <| by
      by_cases hw' : w' = w₀
      · subst hw'; rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self]
      · rw [HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w' hw']
        let eInt := MulSemiringAction.toRingEquiv (GalG F K) (𝓞 K) σ⁻¹
        let w'' : HeightOneSpectrum (𝓞 K) := ⟨Ideal.comap eInt.toRingHom w'.asIdeal, inferInstance, fun h ↦ w'.ne_bot
          ((Submodule.eq_bot_iff _).2 fun z hz ↦ by simpa using congrArg eInt (((Submodule.eq_bot_iff _).1 h) (eInt.symm z) (by rw [Ideal.mem_comap]; simpa using hz)))⟩
        have hw'_smul : w'.asIdeal = σ⁻¹ • w''.asIdeal := by rw [Ideal.pointwise_smul_def]; exact (Ideal.map_comap_of_surjective _ eInt.surjective _).symm
        have hw'' : ∀ x : K, w'.valuation K (σ⁻¹.toRingEquiv x) = w''.valuation K x := valuation_apply_eq_of_asIdeal_eq_smul σ⁻¹ hw'_smul
        have hw''ne : w'' ≠ w := fun h ↦ hw' (HeightOneSpectrum.ext <| by have h1 : w''.asIdeal = σ • w₀.asIdeal := h.symm ▸ hσ.symm; rw [hw'_smul, h1, ← mul_smul, inv_mul_cancel, one_smul])
        rw [HeightOneSpectrum.coe_ideleFiniteCoord, coe_idele_smul, adeleGaloisAction_snd, finiteAdeleGaloisAction_apply,
          finiteAdeleEquiv_apply_eq_adicCompletionCongr σ⁻¹.toRingEquiv hw'', ← HeightOneSpectrum.coe_ideleFiniteCoord w'',
          HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne w'' hw''ne, Units.val_one, map_one, Units.val_one])
  let x_K : (localSplittingModule (F := F) (H := K) v w₀).V := (Rep.splittingModuleIncl (localUnitsRep (F := F) (H := K) v w₀) (localFundamentalClass (F := F) (H := K) v w₀)).hom (Additive.ofMul u₀)
  let c₀ : (ideleClassRep F K).V := Additive.ofMul (IdeleGroup.ofAdicCompletion (𝓞 K) K w₀ u₀ : IdeleClassGroup (𝓞 K) K)
  have hrel_eq : localRelElem F K S C_K ⟨v, hwS⟩ x_K = ideleClassToConeKer F K S ((ideleClassRep F K).ρ.asModuleEquiv.symm c₀) := by
    have hy : (globalSplittingModule F K).ρ.asModuleEquiv.symm ((C_K.ψ v).hom x_K) =
        repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F K) (globalFundamentalClass F K)) ((ideleClassRep F K).ρ.asModuleEquiv.symm c₀) := by
      apply (globalSplittingModule F K).ρ.asModuleEquiv.injective; rw [LinearEquiv.apply_symm_apply, repHomAsLinear_apply, LinearEquiv.apply_symm_apply]
      have hincl := ConcreteCategory.congr_hom (C_K.ψ_incl v) (Additive.ofMul u₀)
      change (C_K.ψ v).hom x_K = ((ideleClassRep F K).splittingModuleIncl (globalFundamentalClass F K)).hom ((localUnitsToIdeleClass (F := F) (H := K) v w₀).hom (Additive.ofMul u₀)) at hincl
      have hloc : (localUnitsToIdeleClass (F := F) (H := K) v w₀).hom (Additive.ofMul u₀) = c₀ := by
        dsimp only [localUnitsToIdeleClass]; erw [Rep.hom_comp, LinearMap.comp_apply]
        change (idelesToIdeleClass F K).hom (Additive.ofMul (IdeleGroup.ofAdicCompletion (𝓞 K) K w₀ u₀)) = c₀; erw [idelesToIdeleClass_hom_apply]; rfl
      rw [hincl, hloc]
    have hsplit0 : splittingToGroupRing F K ((globalSplittingModule F K).ρ.asModuleEquiv.symm ((C_K.ψ v).hom x_K)) = 0 := by
      rw [hy]; have h2 := (ideleClassToConeKer F K S ((ideleClassRep F K).ρ.asModuleEquiv.symm c₀)).2
      rw [LinearMap.mem_ker] at h2; change splittingToGroupRing F K _ + ∑ _ : S, (0 : MonoidAlgebra ℤ (GalG F K)) = 0 at h2; rwa [Finset.sum_const_zero, add_zero] at h2
    exact Subtype.ext <| Prod.ext hy <| by change -Pi.single (M := fun _ : S ↦ MonoidAlgebra ℤ (GalG F K)) ⟨v, hwS⟩ (splittingToGroupRing F K _) = 0; rw [hsplit0, Pi.single_zero, neg_zero]
  rw [show ideleClassToConeKer F K S ((ideleClassRep F K).ρ.asModuleEquiv.symm (f w)) = MonoidAlgebra.single σ (1 : ℤ) • localRelElem F K S C_K ⟨v, hwS⟩ x_K from by
    rw [hrel_eq, ← map_smul]; congr 1; apply (ideleClassRep F K).ρ.asModuleEquiv.injective
    rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply, Representation.asAlgebraHom_single]
    erw [one_smul, Rep.ofMulDistribMulAction_ρ_apply_apply]; change f w = Additive.ofMul (σ • (IdeleGroup.ofAdicCompletion (𝓞 K) K w₀ u₀ : IdeleClassGroup (𝓞 K) K))
    exact congrArg Additive.ofMul (by rw [← hz₀_eq, ideleClass_smul_mk, smul_inv_smul])]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨v, hwS⟩, x_K, rfl⟩)

end Helpers

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- **DKSW Lemma 4.6 / BS2 Lemma 2.2 (module-level isomorphism)**: for every intermediate CM
field `F ⊆ K ⊆ H`, the base change `ℤ[Gal(K/F)] ⊗_{ℤ[Gal(H/F)]} DyadicCone F H S T C_H` is
isomorphic as a `ℤ[Gal(K/F)]`-module to `DyadicCone F K S T C_K` for a descended choice `C_K`. -/
theorem exists_coinvariants_coneEquiv
    (S T : Finset (HeightOneSpectrum (𝓞 F))) (hST : Disjoint S T)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (hS : S.Nonempty) (C_H : DyadicPlaceChoice F H)
    (K : Type) [Field K] [NumberField K] [NumberField.IsCMField K] [Algebra F K] [Algebra K H]
    [IsScalarTower F K H] [IsAbelianGalois F K] :
    letI : Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (MonoidAlgebra ℤ (K ≃ₐ[F] K)) :=
      (groupRingRestrict F H K).toAlgebra
    ∃ (C_K : DyadicPlaceChoice F K),
      Nonempty
        ((MonoidAlgebra ℤ (K ≃ₐ[F] K) ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
            DyadicCone F H S T C_H) ≃ₗ[MonoidAlgebra ℤ (K ≃ₐ[F] K)]
          DyadicCone F K S T C_K) := by
  classical
  let _ := ‹NumberField.IsTotallyReal F›; let _ : Algebra (MonoidAlgebra ℤ (GalG F H)) (MonoidAlgebra ℤ (GalG F K)) := (groupRingRestrict F H K).toAlgebra
  obtain ⟨e, he_norm, he_proj, he_ext⟩ := exists_globalCoinflationEquiv F K H
  have hwK (v : HeightOneSpectrum (𝓞 F)) : ((C_H.wFin v).1.under (𝓞 K)).asIdeal.LiesOver v.asIdeal := ⟨Ideal.ext fun x ↦ by
    change x ∈ v.asIdeal ↔ algebraMap (𝓞 F) (𝓞 K) x ∈ Ideal.comap (algebraMap (𝓞 K) (𝓞 H)) (C_H.wFin v).1.asIdeal; rw [Ideal.mem_comap, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) (𝓞 H)]; exact Ideal.ext_iff.mp (C_H.wFin v).2.over x⟩
  have hψ (v : HeightOneSpectrum (𝓞 F)) := exists_localCoinflation_splittingMap F K H C_H e he_norm he_proj he_ext v
  let C_K : DyadicPlaceChoice F K := { wFin := fun v ↦ ⟨_, hwK v⟩, ψ := fun v ↦ (hψ v).choose, ψ_incl := fun v ↦ (hψ v).choose_spec.1, ψ_proj := fun v ↦ (hψ v).choose_spec.2.1 }
  have hψ_range (v : HeightOneSpectrum (𝓞 F)) : letI := (C_K.wFin v).2
      (Set.range fun x ↦ (globalSplittingModule F K).ρ.asModuleEquiv.symm ((C_K.ψ v).hom x)) =
        Set.range fun x ↦ e ((1 : MonoidAlgebra ℤ (GalG F K)) ⊗ₜ (globalSplittingModule F H).ρ.asModuleEquiv.symm ((C_H.ψ v).hom x)) := (hψ v).choose_spec.2.2
  obtain ⟨v₀, hv₀⟩ := hS; let eKer := coneKerBaseChangeEquiv F K H S ⟨v₀, hv₀⟩ e he_proj; let R_H := MonoidAlgebra ℤ (GalG F H); let R_K := MonoidAlgebra ℤ (GalG F K)
  let _ : Module R_H (DyadicCone F K S T C_K) := Module.compHom _ (groupRingRestrict F H K); have : IsScalarTower R_H R_K (DyadicCone F K S T C_K) := ⟨fun r a m ↦ mul_smul (groupRingRestrict F H K r) a m⟩
  have hsmooth_eval {L : Type} [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (u : smoothSIdeles F L S T) :
      repHomAsLinear (smoothSIdelesToIdeleClass F L S T) ((smoothSIdelesRep F L S T).ρ.asModuleEquiv.symm (Additive.ofMul u)) = (ideleClassRep F L).ρ.asModuleEquiv.symm (Additive.ofMul (u.1 : IdeleClassGroup (𝓞 L) L)) := by
    apply (ideleClassRep F L).ρ.asModuleEquiv.injective; rw [repHomAsLinear_apply]; erw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, smoothSIdelesToIdeleClass, Rep.hom_comp, LinearMap.comp_apply, idelesToIdeleClass_hom_apply]; rfl
  have heKer_local (v : S) (x_H) (x_K)
      (hx : (globalSplittingModule F K).ρ.asModuleEquiv.symm ((C_K.ψ v.1).hom x_K) = e ((1 : R_K) ⊗ₜ (globalSplittingModule F H).ρ.asModuleEquiv.symm ((C_H.ψ v.1).hom x_H))) :
      eKer (1 ⊗ₜ localRelElem F H S C_H v x_H) = localRelElem F K S C_K v x_K := by
    apply Subtype.ext; exact Prod.ext ((congrArg Prod.fst (coneKerBaseChangeEquiv_one_tmul F K H S ⟨v₀, hv₀⟩ e he_proj _)).trans hx.symm)
      (funext fun v' ↦ (congrFun (congrArg Prod.snd (coneKerBaseChangeEquiv_one_tmul F K H S ⟨v₀, hv₀⟩ e he_proj _)) v').trans <| by
        let y_H := (globalSplittingModule F H).ρ.asModuleEquiv.symm ((C_H.ψ v.1).hom x_H)
        change groupRingRestrict F H K (-Pi.single (M := fun _ : S ↦ R_H) v (splittingToGroupRing F H y_H) v') = -Pi.single (M := fun _ : S ↦ R_K) v (splittingToGroupRing F K _) v'; rw [hx, he_proj y_H, map_neg]; simp [Pi.single_apply]; split_ifs <;> simp)
  have heKer_norm (j_H : smoothSIdeles F H S T) :
      eKer (1 ⊗ₜ ideleClassToConeKer F H S (repHomAsLinear (smoothSIdelesToIdeleClass F H S T) ((smoothSIdelesRep F H S T).ρ.asModuleEquiv.symm (Additive.ofMul j_H)))) =
      ideleClassToConeKer F K S ((ideleClassRep F K).ρ.asModuleEquiv.symm (Additive.ofMul (ideleNormMap K H j_H.1 : IdeleClassGroup (𝓞 K) K))) := by
    apply Subtype.ext; exact Prod.ext ((congrArg Prod.fst (coneKerBaseChangeEquiv_one_tmul F K H S ⟨v₀, hv₀⟩ e he_proj _)).trans <| by
        change e (1 ⊗ₜ repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F H) (globalFundamentalClass F H)) _) = repHomAsLinear (Rep.splittingModuleIncl (ideleClassRep F K) (globalFundamentalClass F K)) _; rw [hsmooth_eval j_H, he_norm (j_H.1 : IdeleClassGroup (𝓞 H) H), ideleClassNormMap_mk])
      (funext fun v' ↦ (congrFun (congrArg Prod.snd (coneKerBaseChangeEquiv_one_tmul F K H S ⟨v₀, hv₀⟩ e he_proj _)) v').trans <| map_zero (groupRingRestrict F H K))
  let f₀ : coneKer F H S →ₗ[R_H] DyadicCone F K S T C_K :=
    { toFun := fun z ↦ (coneRelSubmodule F K S T C_K).mkQ (eKer (1 ⊗ₜ z)), map_add' := fun z₁ z₂ ↦ by rw [TensorProduct.tmul_add, map_add, map_add]
      map_smul' := fun r z ↦ by rw [← TensorProduct.smul_tmul, show (r • (1 : R_K)) = groupRingRestrict F H K r • (1 : R_K) from rfl, ← TensorProduct.smul_tmul', map_smul, map_smul]; rfl }
  have hf₀_ker : coneRelSubmodule F H S T C_H ≤ LinearMap.ker f₀ := by
    rw [coneRelSubmodule, Submodule.span_le]; rintro z (⟨j_H, rfl⟩ | ⟨v, x_H, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker]; dsimp only [f₀, LinearMap.coe_mk, AddHom.coe_mk]; rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      let j : smoothSIdeles F H S T := Additive.toMul ((smoothSIdelesRep F H S T).ρ.asModuleEquiv j_H); let hj_mem := ideleNormMap_mem_smoothSIdeles F K H S T hST hS_ram j
      let j_K : (smoothSIdelesRep F K S T).ρ.asModule := (smoothSIdelesRep F K S T).ρ.asModuleEquiv.symm (Additive.ofMul ⟨ideleNormMap K H j.1, hj_mem⟩)
      rw [show j_H = (smoothSIdelesRep F H S T).ρ.asModuleEquiv.symm (Additive.ofMul j) from (LinearEquiv.symm_apply_apply _ _).symm, heKer_norm j, ← hsmooth_eval ⟨ideleNormMap K H j.1, hj_mem⟩]; exact Submodule.subset_span (Or.inl ⟨j_K, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker]; dsimp only [f₀, LinearMap.coe_mk, AddHom.coe_mk]; rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      obtain ⟨x_K, hx_K⟩ := (hψ_range v.1).symm.subset ⟨x_H, rfl⟩; rw [heKer_local v x_H x_K hx_K]; exact Submodule.subset_span (Or.inr ⟨v, x_K, rfl⟩)
  let toConeK : (R_K ⊗[R_H] DyadicCone F H S T C_H) →ₗ[R_K] DyadicCone F K S T C_K := ((coneRelSubmodule F H S T C_H).liftQ f₀ hf₀_ker).liftBaseChange R_K
  let g₀ : coneKer F K S →ₗ[R_K] (R_K ⊗[R_H] DyadicCone F H S T C_H) := ((coneRelSubmodule F H S T C_H).mkQ.baseChange R_K).comp eKer.symm.toLinearMap
  have hg₀_zero {z_H : coneKer F H S} (hz : z_H ∈ coneRelSubmodule F H S T C_H) : g₀ (eKer (1 ⊗ₜ z_H)) = 0 := by
    simp only [g₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hz, TensorProduct.tmul_zero]
  have hg₀_ker : coneRelSubmodule F K S T C_K ≤ LinearMap.ker g₀ := by
    rw [coneRelSubmodule, Submodule.span_le]; rintro z (⟨j_K, rfl⟩ | ⟨v, x_K, rfl⟩)
    · let j : smoothSIdeles F K S T := Additive.toMul ((smoothSIdelesRep F K S T).ρ.asModuleEquiv j_K)
      obtain ⟨j_H, j_S, hj_eq, hjS_inf, hjS_fin⟩ := smoothSIdeles_norm_away_surjective F K H S T hS_ram j
      let c_norm := (ideleClassRep F K).ρ.asModuleEquiv.symm (Additive.ofMul (ideleNormMap K H j_H.1 : IdeleClassGroup (𝓞 K) K))
      let c_S := (ideleClassRep F K).ρ.asModuleEquiv.symm (Additive.ofMul (j_S : IdeleClassGroup (𝓞 K) K))
      have hcK_eq : repHomAsLinear (smoothSIdelesToIdeleClass F K S T) j_K = c_norm + c_S := by
        rw [show j_K = (smoothSIdelesRep F K S T).ρ.asModuleEquiv.symm (Additive.ofMul j) from (LinearEquiv.symm_apply_apply _ _).symm, hsmooth_eval j]
        apply (ideleClassRep F K).ρ.asModuleEquiv.injective; rw [map_add]; dsimp only [c_norm, c_S]
        erw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        exact (congrArg (Additive.ofMul : IdeleClassGroup (𝓞 K) K → _) (by rw [hj_eq, QuotientGroup.mk_mul])).trans (ofMul_mul _ _)
      dsimp only; rw [SetLike.mem_coe, LinearMap.mem_ker, hcK_eq, map_add, map_add]
      have h1 : g₀ (ideleClassToConeKer F K S c_norm) = 0 := by rw [← heKer_norm j_H]; exact hg₀_zero (Submodule.subset_span (Or.inl ⟨_, rfl⟩))
      have h2 : g₀ (ideleClassToConeKer F K S c_S) = 0 := by
        refine Submodule.span_induction (p := fun y _ ↦ g₀ y = 0) ?_ (map_zero g₀) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
          (fun r _ _ ha ↦ by rw [map_smul, ha, smul_zero]) (ideleClassToConeKer_supported_S_mem_span F K S C_K j_S hjS_inf hjS_fin)
        rintro _ ⟨v, x_K', rfl⟩; obtain ⟨x_H, hx_H⟩ := (hψ_range v.1).subset ⟨x_K', rfl⟩; rw [← heKer_local v x_H x_K' hx_H.symm]; exact hg₀_zero (Submodule.subset_span (Or.inr ⟨v, x_H, rfl⟩))
      rw [h1, h2, add_zero]
    · obtain ⟨x_H, hx_H⟩ := (hψ_range v.1).subset ⟨x_K, rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker, ← heKer_local v x_H x_K hx_H.symm]; exact hg₀_zero (Submodule.subset_span (Or.inr ⟨v, x_H, rfl⟩))
  let fromConeK : DyadicCone F K S T C_K →ₗ[R_K] (R_K ⊗[R_H] DyadicCone F H S T C_H) := (coneRelSubmodule F K S T C_K).liftQ g₀ hg₀_ker
  refine ⟨C_K, ⟨LinearEquiv.ofLinearMap toConeK fromConeK ?_ ?_⟩⟩
  · apply LinearMap.ext; intro y; obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply, fromConeK, Submodule.liftQ_apply, g₀, LinearEquiv.coe_toLinearMap]
    have hcomp : toConeK.comp ((coneRelSubmodule F H S T C_H).mkQ.baseChange R_K) = (coneRelSubmodule F K S T C_K).mkQ.comp eKer.toLinearMap := by
      apply LinearMap.ext; intro t; induction t using TensorProduct.inductionOn with
      | tmul r z' =>
        simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, Submodule.mkQ_apply, toConeK, LinearMap.liftBaseChange_tmul, Submodule.liftQ_apply, f₀, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_toLinearMap]
        rw [← Submodule.mkQ_apply, ← Submodule.mkQ_apply, ← map_smul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    exact (LinearMap.congr_fun hcomp (eKer.symm z)).trans (by simp)
  · apply LinearMap.ext; intro t; induction t using TensorProduct.inductionOn with
    | tmul r q =>
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply, toConeK, LinearMap.liftBaseChange_tmul, Submodule.liftQ_apply, f₀, LinearMap.coe_mk, AddHom.coe_mk, map_smul, fromConeK, g₀, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- **F-3 (`RitterWeissDatum₂.coinvariants`)**: for every intermediate CM field `F ⊆ K ⊆ H`, the
`Gal(H/K)`-coinvariants of `DyadicCone F H S T C_H` sit in a short exact sequence
`0 → Cl_S^T(K) → ℤ[Gal(K/F)] ⊗_{ℤ[Gal(H/F)]} DyadicCone → X_{K, S} → 0`. -/
theorem dyadicCone_coinvariants
    (S T : Finset (HeightOneSpectrum (𝓞 F))) (hST : Disjoint S T)
    (hS_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (hS : S.Nonempty) (C_H : DyadicPlaceChoice F H)
    (K : Type) [Field K] [NumberField K] [NumberField.IsCMField K] [Algebra F K] [Algebra K H]
    [IsScalarTower F K H] [IsAbelianGalois F K] :
    letI : Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (MonoidAlgebra ℤ (K ≃ₐ[F] K)) :=
      (groupRingRestrict F H K).toAlgebra
    ∃ (i : rayClassSModule F K S T →ₗ[MonoidAlgebra ℤ (K ≃ₐ[F] K)]
          MonoidAlgebra ℤ (K ≃ₐ[F] K) ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] DyadicCone F H S T C_H)
      (p : MonoidAlgebra ℤ (K ≃ₐ[F] K) ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] DyadicCone F H S T C_H
          →ₗ[MonoidAlgebra ℤ (K ≃ₐ[F] K)] degreeZeroPlacesModule F K ∅ S),
      Function.Injective i ∧ Function.Surjective p ∧ Function.Exact i p := by
  let _ : Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (MonoidAlgebra ℤ (K ≃ₐ[F] K)) :=
    (groupRingRestrict F H K).toAlgebra
  obtain ⟨C_K, ⟨e⟩⟩ := exists_coinvariants_coneEquiv F H S T hST hS_ram hS C_H K
  refine ⟨e.symm.toLinearMap ∘ₗ coneIncl F K S T C_K,
    coneProj F K S T C_K ∘ₗ e.toLinearMap,
    e.symm.injective.comp (coneIncl_injective F K S T hST C_K),
    (coneProj_surjective F K S T C_K).comp e.surjective, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := (coneExact F K S T C_K (e x)).mp hx
    exact ⟨c, e.injective (by simp [hc])⟩
  · rintro ⟨c, rfl⟩
    change coneProj F K S T C_K (e (e.symm (coneIncl F K S T C_K c))) = 0
    rw [e.apply_symm_apply]
    exact (coneExact F K S T C_K _).mpr ⟨c, rfl⟩

end Coinvariants

end Lib.BrumerStark.DyadicRW
