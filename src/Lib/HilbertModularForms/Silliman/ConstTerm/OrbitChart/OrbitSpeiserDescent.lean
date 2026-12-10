module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Instances
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFieldFracEmb
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.Algebra.CharP.Pi
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Twisted Field Embedding, Speiser Descent, and `q`-Expansion Compatibility (`OrbitSpeiserDescent`)

1. `orbitCompToFracℂ`, `orbitTwistedToFracℂ`: meromorphic embeddings of `OrbitCompositumRing` and
   `OrbitTwistedField` into `FractionRing (HolomorphicHalfSpaceRing F)`.
2. `exists_orbitTwisted_span` and `orbitK1ToFracℂ_mem_adjoin_twisted`: Speiser Galois descent
   showing `orbitK1ToFracℂ` lands in `Algebra.adjoin ℂ (Set.range (orbitTwistedToFracℂ M 𝔫 c₀))`.
3. `qd_qExp_toFrac_compat_chart`: compatibility of `orbitK1ToFracℂ` with `qd.qExp` at any
   `p`-unramified cusp `g ∈ GL2Plus F`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain NumberField
  NumberField.InfinitePlace Submodule TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

section TwistedEmb

@[instance_reducible]
def kGlobAlgFracℂ (M : S7CommonGlobalModels P p m_aux hpm) :
    Algebra M.KGlob (FractionRing (HolomorphicHalfSpaceRing F)) :=
  ((algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F))).comp (orbitKGlobToComplex M)).toAlgebra

def orbitCompToFracℂPair (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    { φ : OrbitCompositumRing M 𝔫 c₀ →+* FractionRing (HolomorphicHalfSpaceRing F) //
      ∀ (a : letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫);
          (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField) (b : OrbitEcyc M 𝔫),
        letI : IsDomain M.OGlob := M.isDomain_OGlob
        letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
        letI := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫); letI := kGlobAlgOrbitEcyc M 𝔫
        φ (a ⊗ₜ[M.KGlob] b) =
          orbitK1ToFracℂ M 𝔫 c₀ a *
            algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)) (orbitEcycToComplex M 𝔫 b) } :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫); letI := kGlobAlgOrbitEcyc M 𝔫
  letI := kGlobAlgFracℂ M
  let fL : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField →ₐ[M.KGlob]
      FractionRing (HolomorphicHalfSpaceRing F) :=
    { toRingHom := orbitK1ToFracℂ M 𝔫 c₀, commutes' := fun k ↦ orbitK1ToFracℂ_comp_constHom M 𝔫 c₀ k }
  let fR : OrbitEcyc M 𝔫 →ₐ[M.KGlob] FractionRing (HolomorphicHalfSpaceRing F) :=
    { toRingHom := (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F))).comp (orbitEcycToComplex M 𝔫)
      commutes' := fun k ↦ congrArg (algebraMap ℂ _)
        (RingHom.congr_fun (orbitEcycToComplex_comp_kGlobToOrbitEcyc M 𝔫) k) }
  ⟨(Algebra.TensorProduct.lift fL fR fun _ _ ↦ Commute.all _ _).toRingHom,
    fun a b ↦ Algebra.TensorProduct.lift_tmul fL fR (fun _ _ ↦ Commute.all _ _) a b⟩

/-- Extension of `orbitK1ToFracℂ` to `OrbitCompositumRing M 𝔫 c₀ = K(U') ⊗[M.KGlob] OrbitEcyc M 𝔫`. -/
def orbitCompToFracℂ (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    OrbitCompositumRing M 𝔫 c₀ →+* FractionRing (HolomorphicHalfSpaceRing F) :=
  (orbitCompToFracℂPair M 𝔫 c₀).1

/-- Field embedding `OrbitTwistedField M 𝔫 c₀ →+* Frac(HolomorphicHalfSpaceRing F)`. -/
def orbitTwistedToFracℂ (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    OrbitTwistedField M 𝔫 c₀ →+* FractionRing (HolomorphicHalfSpaceRing F) :=
  (orbitCompToFracℂ M 𝔫 c₀).comp (orbitTwistedValHom M 𝔫 c₀)

theorem orbitCompToFracℂ_tmul (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F)
    (a : letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫);
      (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField) (b : OrbitEcyc M 𝔫) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫); letI := kGlobAlgOrbitEcyc M 𝔫
    orbitCompToFracℂ M 𝔫 c₀ (a ⊗ₜ[M.KGlob] b) =
      orbitK1ToFracℂ M 𝔫 c₀ a *
        algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)) (orbitEcycToComplex M 𝔫 b) :=
  (orbitCompToFracℂPair M 𝔫 c₀).2 a b

end TwistedEmb

section SpeiserDescent

/-- **Speiser / Galois descent:** every element of `OrbitCompositumRing M 𝔫 c₀` is a finite
`OrbitEcyc M 𝔫`-linear combination of elements of `OrbitTwistedField M 𝔫 c₀`. -/
theorem exists_orbitTwisted_span (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (z : OrbitCompositumRing M 𝔫 c₀) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
    letI := kGlobAlgOrbitEcyc M 𝔫
    ∃ (n : ℕ) (c : Fin n → OrbitEcyc M 𝔫) (t : Fin n → OrbitTwistedField M 𝔫 c₀),
      z = ∑ i : Fin n, ((1 : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField) ⊗ₜ[M.KGlob] c i) *
        orbitTwistedValHom M 𝔫 c₀ (t i) := by
  classical
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let k := M.KGlob; let E := OrbitEcyc M 𝔫; let G := E ≃ₐ[k] E
  have : FiniteDimensional k E := finiteDimensional_orbitEcyc M 𝔫
  have : IsGalois k E := isGalois_orbitEcyc M 𝔫
  let : Fintype G := Fintype.ofFinite G
  let d := Module.finrank k E
  let b : Module.Basis (Fin d) k E := Module.finBasis k E
  let T : (Fin d → E) →ₗ[E] (G → E) :=
    { toFun := fun v σ ↦ ∑ i : Fin d, v i * σ (b i)
      map_add' := fun u v ↦ funext fun σ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ funext fun σ ↦ by
        simp [RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  let T' : (G → E) →ₗ[E] (Fin d → E) :=
    { toFun := fun w i ↦ ∑ σ : G, w σ * σ (b i)
      map_add' := fun u v ↦ funext fun i ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w ↦ funext fun i ↦ by
        simp [RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hT'_inj : Function.Injective T' := by
    rw [injective_iff_map_eq_zero]; intro w hw
    have hli : LinearIndependent E (fun σ : G ↦ (σ.toAlgHom.toLinearMap : E →ₗ[k] E)) :=
      (linearIndependent_algHom_toLinearMap k E E).comp (fun σ : G ↦ σ.toAlgHom)
        AlgEquiv.coe_toAlgHom_injective
    have hsum0 : ∑ σ : G, w σ • (σ.toAlgHom.toLinearMap : E →ₗ[k] E) = 0 := by
      refine b.ext fun i ↦ ?_; simpa [T'] using congrFun hw i
    exact funext (Fintype.linearIndependent_iff.mp hli w hsum0)
  have hcard : Fintype.card G = d := by
    rw [← Nat.card_eq_fintype_card]; exact IsGalois.card_aut_eq_finrank k E
  let M_mat : Matrix G (Fin d) E := Matrix.of fun σ i ↦ σ (b i)
  have hM_mulVec_inj : Function.Injective (Matrix.mulVec M_matᵀ) := by
    have heq : Matrix.mulVec M_matᵀ = T' := funext fun w ↦ funext fun i ↦ by
      simp [Matrix.mulVec, dotProduct, M_mat, T', mul_comm]
    rw [heq]; exact hT'_inj
  have hT_surj : Function.Surjective T := by
    have heq : Matrix.mulVec M_mat = T := funext fun v ↦ funext fun σ ↦ by
      simp [Matrix.mulVec, dotProduct, M_mat, T, mul_comm]
    rw [← heq]
    let eG : G ≃ Fin d := Fintype.equivFinOfCardEq hcard
    let A : Matrix (Fin d) (Fin d) E := M_mat.submatrix eG.symm id
    have hAT_inj : Function.Injective (Matrix.mulVec Aᵀ) := by
      intro u₁ u₂ hu
      have h1 : Matrix.mulVec M_matᵀ (u₁ ∘ eG) = Matrix.mulVec M_matᵀ (u₂ ∘ eG) := by
        ext i; simpa [Matrix.mulVec, dotProduct, A, M_mat, ← eG.sum_comp] using congrFun hu i
      have h2 := hM_mulVec_inj h1
      ext j; simpa using congrFun h2 (eG.symm j)
    have hA_det : IsUnit A.det := by
      rw [← Matrix.det_transpose]
      let eLin := LinearEquiv.ofBijective (Matrix.toLin' Aᵀ)
        ⟨hAT_inj, LinearMap.surjective_of_injective hAT_inj⟩
      exact Matrix.isUnit_det_of_left_inverse (B := eLin.symm.toLinearMap.toMatrix') (by
        conv_lhs => rhs; rw [← LinearMap.toMatrix'_toLin' Aᵀ]
        rw [← LinearMap.toMatrix'_comp,
          show (eLin.symm : (Fin d → E) →ₗ[E] (Fin d → E)) ∘ₗ Matrix.toLin' Aᵀ = LinearMap.id from
            eLin.symm_comp,
          LinearMap.toMatrix'_id])
    intro y
    refine ⟨A⁻¹.mulVec (y ∘ eG.symm), ?_⟩
    ext σ
    have hmul := congrFun (Matrix.mulVec_mulVec (y ∘ eG.symm) A A⁻¹) (eG σ)
    rw [Matrix.mul_nonsing_inv A hA_det, Matrix.one_mulVec] at hmul
    have hA_entry (i : Fin d) : A (eG σ) i = σ (b i) := by simp [A, M_mat]
    have hM_entry (i : Fin d) : M_mat σ i = σ (b i) := rfl
    simpa only [Matrix.mulVec, dotProduct, hA_entry, hM_entry, Function.comp_apply,
      eG.apply_symm_apply, eG.symm_apply_apply] using hmul
  obtain ⟨v, hv⟩ := hT_surj (Pi.single (1 : G) (1 : E))
  let t (i : Fin d) : OrbitTwistedField M 𝔫 c₀ :=
    ⟨⟨∑ τ : G, orbitDiagGalAct M 𝔫 c₀ τ ((1 ⊗ₜ[k] b i) * z), fun σ ↦ by
      rw [map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ ↦ ?_
      change orbitDiagGalAct M 𝔫 c₀ σ (orbitDiagGalAct M 𝔫 c₀ τ ((1 ⊗ₜ[k] b i) * z)) =
        orbitDiagGalAct M 𝔫 c₀ (σ * τ) ((1 ⊗ₜ[k] b i) * z)
      rw [(orbitDiagGalAct M 𝔫 c₀).map_mul]; rfl⟩⟩
  refine ⟨d, v, t, ?_⟩
  have htw (i : Fin d) : orbitTwistedValHom M 𝔫 c₀ (t i) =
      ∑ τ : G, orbitDiagGalAct M 𝔫 c₀ τ ((1 ⊗ₜ[k] b i) * z) := rfl
  have hcalc : ∑ i : Fin d, ((1 : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField) ⊗ₜ[k] v i) *
      orbitTwistedValHom M 𝔫 c₀ (t i) =
      ∑ τ : G, ((1 : (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField) ⊗ₜ[k] (T v τ)) *
        orbitDiagGalAct M 𝔫 c₀ τ z := by
    simp_rw [htw, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp_rw [map_mul, ← mul_assoc]; rw [← Finset.sum_mul]; congr 1
    have hdiag (i : Fin d) : orbitDiagGalAct M 𝔫 c₀ τ (1 ⊗ₜ[k] b i) = 1 ⊗ₜ[k] τ (b i) := by
      dsimp only [orbitDiagGalAct, MonoidHom.coe_mk, OneHom.coe_mk, Algebra.TensorProduct.congr,
        AlgEquiv.ofAlgHom_apply]
      erw [Algebra.TensorProduct.map_tmul]
      rw [map_one]; rfl
    simp_rw [hdiag, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.tmul_sum]; rfl
  rw [hcalc, hv, Finset.sum_eq_single (1 : G)]
  · simp [Pi.single_eq_same, ← Algebra.TensorProduct.one_def]
  · intro τ _ hτ; simp [Pi.single_eq_of_ne hτ]
  · intro h; exact absurd (Finset.mem_univ (1 : G)) h

/-- Every element of `orbitK1ToFracℂ`'s range lies in the `ℂ`-subalgebra generated by
`orbitTwistedToFracℂ`. -/
theorem orbitK1ToFracℂ_mem_adjoin_twisted (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (x : letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫);
      (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField) :
    orbitK1ToFracℂ M 𝔫 c₀ x ∈ Algebra.adjoin ℂ (Set.range (orbitTwistedToFracℂ M 𝔫 c₀)) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  obtain ⟨n, c, t, hspan⟩ := exists_orbitTwisted_span M 𝔫 c₀ (x ⊗ₜ[M.KGlob] (1 : OrbitEcyc M 𝔫))
  have h1 : orbitK1ToFracℂ M 𝔫 c₀ x = orbitCompToFracℂ M 𝔫 c₀ (x ⊗ₜ[M.KGlob] (1 : OrbitEcyc M 𝔫)) := by
    rw [orbitCompToFracℂ_tmul, map_one, map_one, mul_one]
  rw [h1, hspan, map_sum]
  refine Subalgebra.sum_mem _ fun i _ ↦ ?_
  rw [map_mul, orbitCompToFracℂ_tmul, map_one, one_mul]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨t i, rfl⟩)

end SpeiserDescent

section QExpCompatibility

theorem qd_qExp_toFrac_compat_chart (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F)
    {cp : OrbitCuspParams M 𝔫 c₀ g} (qd : OrbitK1QExpData M 𝔫 c₀ cp)
    (b : Γ(orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫), qd.ch.W_K1)) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : Nonempty qd.ch.W_K1 :=
      ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point qd.ch.τ₀).left (IsLocalRing.closedPoint ℂ),
        qd.ch.hW_K1_pt trivial⟩⟩
    ∃ (N D : FormalQSeries F cp.M_big ℂ) (fN fD : HolomorphicHalfSpaceRing F),
      D ≠ 0 ∧ fD ≠ 0 ∧
      IsConvergentQSeries N fN.1 ∧ IsConvergentQSeries D fD.1 ∧
      mapFracFormalQSeriesRing cp.M_big (bigCycToComplex M 𝔫 cp.D cp.hD_div).injective
          (qd.qExp ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField qd.ch.W_K1 b)) =
        algebraMap _ _ N / algebraMap _ _ D ∧
      gl2SmulFracℂ hg (orbitK1ToFracℂ M 𝔫 c₀
          ((orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).germToFunctionField qd.ch.W_K1 b)) =
        algebraMap (HolomorphicHalfSpaceRing F) _ fN / algebraMap (HolomorphicHalfSpaceRing F) _ fD := by
  let : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let U' := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : AlgebraicGeometry.IsIntegral U' := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Nonempty qd.ch.W_K1 :=
    ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point qd.ch.τ₀).left (IsLocalRing.closedPoint ℂ),
      qd.ch.hW_K1_pt trivial⟩⟩
  let ιℂ := bigCycToComplex M 𝔫 cp.D cp.hD_div
  obtain ⟨N₀, D₀, hD₀, -, -, hqE, fN₀, fD₀, hfN₀, hfD₀, hev⟩ := qd.hqExp_eval_W b
  let N : FormalQSeries F cp.M_big ℂ := TateCuspData.mapFormalQSeries ιℂ N₀
  let D : FormalQSeries F cp.M_big ℂ := TateCuspData.mapFormalQSeries ιℂ D₀
  have hD_ne : D ≠ 0 := fun h0 ↦ hD₀ <| FormalQSeries.ext <| funext fun ν ↦
    ιℂ.injective ((congrArg (fun q : FormalQSeries F cp.M_big ℂ ↦ q.coeff ν) h0).trans (map_zero ιℂ).symm)
  let fN : HolomorphicHalfSpaceRing F := ⟨fN₀, differentiableOn_of_isConvergentQSeries hfN₀⟩
  let fD : HolomorphicHalfSpaceRing F := ⟨fD₀, differentiableOn_of_isConvergentQSeries hfD₀⟩
  have hfD_ne : fD ≠ 0 := fun h0 ↦ by
    have h1 := (hev (g⁻¹ • qd.ch.τ₀) (by rw [← gl2_mul_smul, mul_inv_cancel, one_smul]; exact qd.ch.hW_K1_pt)).1
    exact h1 (congrFun (congrArg Subtype.val h0) _)
  refine ⟨N, D, fN, fD, hD_ne, hfD_ne, hfN₀, hfD₀, ?_, ?_⟩
  · rw [hqE, map_div₀, mapFracFormalQSeriesRing_algebraMap, mapFracFormalQSeriesRing_algebraMap]
  · let qd0 := stdBaseQD M 𝔫 c₀
    let : Nonempty qd0.ch.W_K1 :=
      ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point qd0.ch.τ₀).left (IsLocalRing.closedPoint ℂ),
        qd0.ch.hW_K1_pt trivial⟩⟩
    let : IsDomain Γ(U', qd0.ch.W_K1) :=
      Function.Injective.isDomain (orbitK1ChartToFracℂ M 𝔫 c₀) (orbitK1ChartToFracℂ_injective M 𝔫 c₀)
    let : Algebra Γ(U', qd0.ch.W_K1) U'.functionField := (U'.germToFunctionField qd0.ch.W_K1).hom.toAlgebra
    let : IsFractionRing Γ(U', qd0.ch.W_K1) U'.functionField :=
      functionField_isFractionRing_of_isAffineOpen U' qd0.ch.W_K1 qd0.ch.hW_K1_aff
    obtain ⟨⟨a, s⟩, hab⟩ := IsLocalization.mk'_surjective (Γ(U', qd0.ch.W_K1))⁰
      ((U'.germToFunctionField qd.ch.W_K1).hom b)
    have hgb : (U'.germToFunctionField qd.ch.W_K1).hom b =
        (U'.germToFunctionField qd0.ch.W_K1).hom a / (U'.germToFunctionField qd0.ch.W_K1).hom s.1 := by
      rw [← hab]; exact IsFractionRing.mk'_eq_div s
    have hres_eq : (U'.presheaf.map (homOfLE (inf_le_left : qd.ch.W_K1 ⊓ qd0.ch.W_K1 ≤ qd.ch.W_K1)).op) b *
        (U'.presheaf.map (homOfLE inf_le_right).op) s.1 =
        (U'.presheaf.map (homOfLE inf_le_right).op) a := by
      have : Nonempty (qd.ch.W_K1 ⊓ qd0.ch.W_K1 : U'.Opens) :=
        ⟨⟨genericPoint U', ⟨qd.ch.hτ₀_gen ▸ qd.ch.hW_K1_pt trivial,
          qd0.ch.hτ₀_gen ▸ qd0.ch.hW_K1_pt trivial⟩⟩⟩
      apply U'.germToFunctionField_injective (qd.ch.W_K1 ⊓ qd0.ch.W_K1)
      have hs0 : (U'.germToFunctionField qd0.ch.W_K1).hom s.1 ≠ 0 :=
        (map_ne_zero_iff _ (U'.germToFunctionField_injective qd0.ch.W_K1)).mpr (nonZeroDivisors.ne_zero s.2)
      have hrl (x) : (U'.germToFunctionField (qd.ch.W_K1 ⊓ qd0.ch.W_K1)).hom
          ((U'.presheaf.map (homOfLE inf_le_left).op) x) = (U'.germToFunctionField qd.ch.W_K1).hom x :=
        ConcreteCategory.congr_hom (U'.presheaf.germ_res (homOfLE inf_le_left) (genericPoint U')
          (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _)) x
      have hrr (x) : (U'.germToFunctionField (qd.ch.W_K1 ⊓ qd0.ch.W_K1)).hom
          ((U'.presheaf.map (homOfLE inf_le_right).op) x) = (U'.germToFunctionField qd0.ch.W_K1).hom x :=
        ConcreteCategory.congr_hom (U'.presheaf.germ_res (homOfLE inf_le_right) (genericPoint U')
          (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _)) x
      rw [map_mul, hrl, hrr, hrr, hgb, div_mul_cancel₀ _ hs0]
    let pa := exists_hol_pair_of_section (stdBaseG_mem_GL2Plus M 𝔫 c₀) qd0 a
    let ps := exists_hol_pair_of_section (stdBaseG_mem_GL2Plus M 𝔫 c₀) qd0 s.1
    let aN := pa.choose; let aD := pa.choose_spec.choose
    let sN := ps.choose; let sD := ps.choose_spec.choose
    have haD : aD ≠ 0 := pa.choose_spec.choose_spec.1
    let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
    have hsN : sN ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero s.2 (orbitK1ChartToFracℂ_injective M 𝔫 c₀ (by
      have hval : orbitK1ChartToFracℂ M 𝔫 c₀ s.1 = ιH sN / ιH sD := rfl
      rw [hval, h0, ιH.map_zero, zero_div, map_zero]))
    rw [hgb, map_div₀, map_div₀, orbitK1ToFracℂ_germ, orbitK1ToFracℂ_germ]
    change gl2SmulFracℂ hg (ιH aN / ιH aD) / gl2SmulFracℂ hg (ιH sN / ιH sD) = _
    rw [map_div₀, map_div₀, gl2SmulFracℂ_algebraMap, gl2SmulFracℂ_algebraMap,
      gl2SmulFracℂ_algebraMap, gl2SmulFracℂ_algebraMap,
      show (ιH (gl2SmulHol hg aN) / ιH (gl2SmulHol hg aD)) /
            (ιH (gl2SmulHol hg sN) / ιH (gl2SmulHol hg sD)) =
          (ιH (gl2SmulHol hg aN) * ιH (gl2SmulHol hg sD)) /
            (ιH (gl2SmulHol hg aD) * ιH (gl2SmulHol hg sN)) by
        simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring,
      ← ιH.map_mul, ← ιH.map_mul]
    have hden1 : algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
        (gl2SmulHol hg aD * gl2SmulHol hg sN) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        (mul_ne_zero ((map_ne_zero_iff _ (gl2SmulHol hg).injective).mpr haD)
          ((map_ne_zero_iff _ (gl2SmulHol hg).injective).mpr hsN))
    have hden2 : algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) fD ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hfD_ne
    rw [div_eq_div_iff hden1 hden2, ← ιH.map_mul, ← ιH.map_mul]; congr 1; rw [← sub_eq_zero]
    let τ₁ := g⁻¹ • qd.ch.τ₀
    have hτ₁_W : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ₁)).left qd.ch.W_K1 := by
      simpa only [τ₁, ← gl2_mul_smul, mul_inv_cancel, one_smul] using qd.ch.hW_K1_pt
    have hτ₁_W0 : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ₁)).left qd0.ch.W_K1 := by
      have hgt : ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ₁)).left (IsLocalRing.closedPoint ℂ) =
          genericPoint U' := by
        simpa only [τ₁, ← gl2_mul_smul, mul_inv_cancel, one_smul] using qd.ch.hτ₀_gen
      intro (x : Spec (.of ℂ)) _
      have hx : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
      change ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ₁)).left x ∈ qd0.ch.W_K1
      rw [hx, hgt, ← qd0.ch.hτ₀_gen]; exact qd0.ch.hW_K1_pt trivial
    obtain ⟨hd, _⟩ := differentiableOn_gl2Smul_map hg
    have hcont : ContinuousAt (fun z : InfinitePlace F → ℂ ↦ fun w ↦
        ((g • (fun v ↦ UpperHalfPlane.ofComplex (z v))) w : ℂ)) (fun w ↦ (τ₁ w : ℂ)) :=
      (hd.continuousOn _ fun w ↦ (τ₁ w).im_pos).continuousAt (isOpen_halfSpaceSet.mem_nhds fun w ↦ (τ₁ w).im_pos)
    have hgt1 : (fun w ↦ ((g • (fun v ↦ UpperHalfPlane.ofComplex ((τ₁ v : ℂ)))) w : ℂ)) =
        fun w ↦ ((g • τ₁) w : ℂ) := by
      funext w
      have h1 : (fun v ↦ UpperHalfPlane.ofComplex ((τ₁ v : ℂ))) = τ₁ :=
        funext fun v ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₁ v).im_pos
      rw [h1]
    have hnhd1 := hcont.tendsto.eventually (hgt1.symm ▸ qd.ch.hW_K1_nhd (g • τ₁) hτ₁_W)
    have hnhd0 := hcont.tendsto.eventually (hgt1.symm ▸ qd0.ch.hW_K1_nhd (g • τ₁) hτ₁_W0)
    refine holomorphic_eq_zero_of_nhd (τ₀ := τ₁) ?_
    filter_upwards [hnhd1, hnhd0] with z hz1 hz0
    have heqτ : (fun w ↦ UpperHalfPlane.ofComplex (((g • (fun v ↦ UpperHalfPlane.ofComplex (z v))) w : ℂ))) =
        g • (fun v ↦ UpperHalfPlane.ofComplex (z v)) :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos _
    rw [heqτ] at hz1 hz0
    let τz := fun v ↦ UpperHalfPlane.ofComplex (z v)
    have hof_mul : ofSection b (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τz)).left *
        ofSection s.1 (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τz)).left =
        ofSection a (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τz)).left := by
      have h1 := congrArg (fun u : Γ(U', qd.ch.W_K1 ⊓ qd0.ch.W_K1) ↦ ofSection u (.of ℂ)
        ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τz)).left) hres_eq
      have hinf : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τz)).left (qd.ch.W_K1 ⊓ qd0.ch.W_K1) :=
        landsIn_inf.2 ⟨hz1, hz0⟩
      have hb_eq : ofSection ((U'.presheaf.map (homOfLE (inf_le_left : qd.ch.W_K1 ⊓ qd0.ch.W_K1 ≤ qd.ch.W_K1)).op) b)
          (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τz)).left =
          ofSection b (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τz)).left :=
        PointFn.ofSection_map b (homOfLE inf_le_left).op hinf
      have hs_eq : ofSection ((U'.presheaf.map (homOfLE (inf_le_right : qd.ch.W_K1 ⊓ qd0.ch.W_K1 ≤ qd0.ch.W_K1)).op) s.1)
          (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τz)).left =
          ofSection s.1 (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τz)).left :=
        PointFn.ofSection_map s.1 (homOfLE inf_le_right).op hinf
      have ha_eq : ofSection ((U'.presheaf.map (homOfLE (inf_le_right : qd.ch.W_K1 ⊓ qd0.ch.W_K1 ≤ qd0.ch.W_K1)).op) a)
          (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τz)).left =
          ofSection a (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τz)).left :=
        PointFn.ofSection_map a (homOfLE inf_le_right).op hinf
      rw [map_mul] at h1
      change ofSection ((U'.presheaf.map (homOfLE inf_le_left).op) b) (.of ℂ) _ *
          ofSection ((U'.presheaf.map (homOfLE inf_le_right).op) s.1) (.of ℂ) _ =
        ofSection ((U'.presheaf.map (homOfLE inf_le_right).op) a) (.of ℂ) _ at h1
      rwa [hb_eq, hs_eq, ha_eq] at h1
    have hfb := (hev τz hz1).2
    have hfa := (pa.choose_spec.choose_spec.2 (g • τz) hz0).2
    have hfs := (ps.choose_spec.choose_spec.2 (g • τz) hz0).2
    change aN.1 (g • τz) * sD.1 (g • τz) * fD₀ τz - fN₀ τz * (aD.1 (g • τz) * sN.1 (g • τz)) = 0
    rw [hfb, hfa, hfs, ← hof_mul]; ring

end QExpCompatibility

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
