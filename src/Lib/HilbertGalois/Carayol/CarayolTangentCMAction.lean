module

public import Lib.HilbertGalois.Carayol.CarayolArchRiemann
public import Lib.HilbertGalois.Carayol.CarayolMoritaSplitting
public import Lib.Shimura.ComplexTheta.AppellHumbertData
public import Lib.HilbertGalois.Carayol.CarayolSpanningCoords
public import Lib.HilbertGalois.Carayol.CarayolDrinfeldRigidity
public import Lib.HilbertGalois.Carayol.CarayolMoritaDeformation
public import Lib.Shimura.ArcExtension
public import Lib.General.Analysis.HolomorphicIntegrals
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
public import Lib.General.Geometry.GeometricPoints
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Lib.General.Algebra.MultivariatePolynomials
import Lib.General.Geometry.SerreTheorem
import Lib.Shimura.AbelianScheme.Pairings
import Lib.Shimura.Deformation.TangentBound
import Lib.Shimura.Uniformisation.AppellHumbert
import Lib.Shimura.Uniformisation.LieExponential
import Lib.Shimura.Uniformisation.TorusModel
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

variable {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
  [IsCMField (cmCompositum F d)]
  {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
  {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
  (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ)

lemma carayolCMActionFun_apply_eq (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    (z : UpperHalfPlane) (c : 𝓞 (cmCompositum F d)) (u : carayolTangentSpace F)
    (τ : InfinitePlace F) (i j : Fin 2) :
    carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u τ i j =
      (open scoped Classical in
       if τ = τ₀ then (if j = 0 then cmEmbAt F d τ₀ (c : cmCompositum F d)
         else star (cmEmbAt F d τ₀ (c : cmCompositum F d)))
       else star (cmEmbAt F d τ (c : cmCompositum F d))) * u τ i j := by
  have hsig := carayolTangentMap_cm_signature τ₀ (fun _ ↦ -1) d z (c : cmCompositum F d)
    (carayolTangentInvMap τ₀ (fun _ ↦ -1) z (fun τ'' ↦ Matrix.of (u τ'')))
  have hinv := (carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z).2.1
    (fun τ'' ↦ Matrix.of (u τ''))
  open scoped Classical in
  by_cases hτ : τ = τ₀
  · subst hτ
    fin_cases j
    · simpa [carayolCMActionFun, hinv, show ¬((0 : ℝ) < -1) by norm_num] using hsig.1 i
    · simpa [carayolCMActionFun, hinv, show ¬((0 : ℝ) < -1) by norm_num] using hsig.2.1 i
  · simpa [carayolCMActionFun, hτ, hinv, show ¬((0 : ℝ) < -1) by norm_num] using hsig.2.2 τ hτ i j

lemma carayolCMActionFun_beta_proj_props (τ₀ : InfinitePlace F) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (z : UpperHalfPlane) :
    let β := carayolHalfInt F d
    let emb₀ : 𝓞 (cmCompositum F d) →+* ℂ :=
      (cmEmbAt F d τ₀).comp (algebraMap (𝓞 (cmCompositum F d)) (cmCompositum F d))
    let Fcm := fun c : 𝓞 (cmCompositum F d) ↦
      LinearMap.toContinuousLinearMap
        { toFun := carayolCMActionFun τ₀ (fun _ ↦ -1) d z c
          map_add' := fun u v ↦ by
            ext τ i j; simp only [carayolCMActionFun_apply_eq, Pi.add_apply, mul_add]
          map_smul' := fun r u ↦ by
            ext τ i j; simp only [carayolCMActionFun_apply_eq, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply]; ring }
    let P_op : carayolTangentSpace F →ₗ[ℂ] carayolTangentSpace F :=
      (emb₀ (star β - β))⁻¹ • ((Fcm (star β)).toLinearMap - emb₀ β • LinearMap.id)
    (∀ a u, Fcm a (Fcm (star β) u - emb₀ β • u) =
      emb₀ a • (Fcm (star β) u - emb₀ β • u)) ∧
    (∀ u, Fcm (star β) (Fcm (star β) u - emb₀ β • u) - emb₀ β • (Fcm (star β) u - emb₀ β • u) =
      emb₀ (star β - β) • (Fcm (star β) u - emb₀ β • u)) ∧
    Module.finrank ℂ (LinearMap.range P_op) = 2 := by
  intro β emb₀ Fcm P_op
  have hβ_τ (τ : InfinitePlace F) :
      cmEmbAt F d τ (β : cmCompositum F d) = emb₀ β := by
    change cmEmbAt F d τ ((1 + sqrtNegDGen F d) / 2) = cmEmbAt F d τ₀ ((1 + sqrtNegDGen F d) / 2)
    simp only [map_div₀, map_add, map_one, map_ofNat, (cmEmbAt_spec d τ).2.1,
      (cmEmbAt_spec d τ₀).2.1]
  have hstar_emb (τ : InfinitePlace F) (c : 𝓞 (cmCompositum F d)) :
      star (cmEmbAt F d τ (c : cmCompositum F d)) =
        cmEmbAt F d τ ((star c : 𝓞 (cmCompositum F d)) : cmCompositum F d) := by
    rw [← (cmEmbAt_spec d τ).2.2]; rfl
  have hstar_τ (τ : InfinitePlace F) :
      cmEmbAt F d τ ((star β : 𝓞 (cmCompositum F d)) : cmCompositum F d) = emb₀ (star β) := by
    rw [← hstar_emb τ β, hβ_τ τ]
    exact hstar_emb τ₀ β
  have hstar_star_sq : star (emb₀ (star β)) = emb₀ β := by
    change star (cmEmbAt F d τ₀ ((star β : 𝓞 (cmCompositum F d)) : cmCompositum F d)) = emb₀ β
    rw [hstar_emb τ₀ (star β), star_star]
    rfl
  have hdiff_ne : emb₀ (star β - β) ≠ 0 := by
    intro h0
    have hne : star β - β ≠ 0 := by
      intro hsub
      have h1 : (2 : cmCompositum F d) * (β : cmCompositum F d) = 1 := by
        have h2 := congrArg (fun x : 𝓞 (cmCompositum F d) ↦ (x : cmCompositum F d)) (sub_eq_zero.mp hsub)
        rw [carayolHalfInt_star] at h2
        change (1 : cmCompositum F d) - (β : cmCompositum F d) = (β : cmCompositum F d) at h2
        linear_combination -h2
      have h2 := carayolHalfInt_two_mul_sub_one (F := F) d
      rw [h1, sub_self] at h2
      have hsq := sqrtNegDGen_sq F d
      rw [← h2] at hsq
      have hd0 : (d : cmCompositum F d) = 0 := by simpa using hsq.symm
      have hd_ne : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
      exact hd_ne (Nat.cast_eq_zero.mp hd0)
    exact hne (Subtype.ext ((cmEmbAt F d τ₀).injective (by
      change emb₀ (star β - β) = (cmEmbAt F d τ₀) 0
      rw [h0, map_zero])))
  have hP_raw (u : carayolTangentSpace F) (τ : InfinitePlace F) (i j : Fin 2) :
      (Fcm (star β) u - emb₀ β • u) τ i j =
        open scoped Classical in
        if τ = τ₀ ∧ j = 0 then emb₀ (star β - β) * u τ₀ i 0 else 0 := by
    change carayolCMActionFun τ₀ (fun _ ↦ -1) d z (star β) u τ i j - emb₀ β * u τ i j = _
    rw [carayolCMActionFun_apply_eq]
    open scoped Classical in
    by_cases hτ : τ = τ₀
    · subst hτ
      rcases j with ⟨_ | _ | _, hj⟩
      · simp only [Fin.mk_zero, ↓reduceIte, true_and, hstar_τ τ, map_sub]; ring
      · have h10 : (⟨1, hj⟩ : Fin 2) ≠ 0 := fun h ↦ by cases h
        simp only [h10, ↓reduceIte, and_false, hstar_τ τ, hstar_star_sq, sub_self]
      · omega
    · simp [hτ, hβ_τ τ]
  refine ⟨fun a u ↦ ?_, fun u ↦ ?_, ?_⟩
  · ext τ i j
    change carayolCMActionFun τ₀ (fun _ ↦ -1) d z a (Fcm (star β) u - emb₀ β • u) τ i j =
      emb₀ a * (Fcm (star β) u - emb₀ β • u) τ i j
    rw [carayolCMActionFun_apply_eq, hP_raw]
    open scoped Classical in
    by_cases h : τ = τ₀ ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; simp [emb₀]
    · simp [h]
  · ext τ i j
    change carayolCMActionFun τ₀ (fun _ ↦ -1) d z (star β) (Fcm (star β) u - emb₀ β • u) τ i j -
      emb₀ β * (Fcm (star β) u - emb₀ β • u) τ i j =
      emb₀ (star β - β) * (Fcm (star β) u - emb₀ β • u) τ i j
    rw [carayolCMActionFun_apply_eq, hP_raw]
    open scoped Classical in
    by_cases h : τ = τ₀ ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; simp [emb₀, map_sub]; ring
    · simp [h]
  · have hP_apply (u : carayolTangentSpace F) (τ : InfinitePlace F) (i j : Fin 2) :
        P_op u τ i j =
          open scoped Classical in if τ = τ₀ ∧ j = 0 then u τ₀ i 0 else 0 := by
      change (emb₀ (star β - β))⁻¹ * (Fcm (star β) u - emb₀ β • u) τ i j = _
      rw [hP_raw]
      open scoped Classical in
      split_ifs with h
      · rw [← mul_assoc, inv_mul_cancel₀ hdiff_ne, one_mul]
      · simp
    let incl : (Fin 2 → ℂ) →ₗ[ℂ] carayolTangentSpace F :=
      { toFun := fun v τ i j ↦ open scoped Classical in if τ = τ₀ ∧ j = 0 then v i else 0
        map_add' := fun v₁ v₂ ↦ by
          ext τ i j; open scoped Classical in by_cases h : τ = τ₀ ∧ j = 0 <;> simp [h]
        map_smul' := fun c v ↦ by
          ext τ i j; open scoped Classical in by_cases h : τ = τ₀ ∧ j = 0 <;> simp [h] }
    have h_range : LinearMap.range P_op = LinearMap.range incl := by
      ext w
      constructor
      · rintro ⟨u, rfl⟩
        refine ⟨fun i ↦ u τ₀ i 0, ?_⟩
        ext τ i j
        rw [hP_apply]
        rfl
      · rintro ⟨v, rfl⟩
        refine ⟨incl v, ?_⟩
        ext τ i j
        rw [hP_apply]
        open scoped Classical in
        by_cases h : τ = τ₀ ∧ j = 0
        · rcases h with ⟨rfl, rfl⟩; simp [incl]
        · simp [h, incl]
    have h_inj : Function.Injective incl := by
      intro v₁ v₂ h
      ext i
      simpa [incl] using congrFun (congrFun (congrFun h τ₀) i) 0
    rw [h_range, LinearMap.finrank_range_of_inj h_inj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]

omit [NumberField F] [NumberField.IsTotallyReal F] [Fact (d % 4 = 3)]
  [IsCMField (cmCompositum F d)] in
lemma carayol_memQuatOrderIdeal_mul_P_eq_zero {g : ℕ} {R : Type} [CommRing R]
    {u : New.FinPlace F} (ρ : 𝓞 (cmCompositum F d) →+* R)
    (hu : ∀ a : 𝓞 F, a ∈ u.asIdeal → ρ (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a) = 0)
    (mE : 𝓞 (cmCompositum F d) → Matrix (Fin g) (Fin g) R)
    (mD : 𝒪.carrier → Matrix (Fin g) (Fin g) R)
    (hmD_add : ∀ q₁ q₂, mD (q₁ + q₂) = mD q₁ + mD q₂)
    (hmD_mul : ∀ q₁ q₂, mD (q₁ * q₂) = mD q₁ * mD q₂)
    (hmD_int : ∀ a : 𝓞 F, mD ⟨algebraMap F D.Carrier (a : F), 𝒪.int_mem a⟩ =
      mE (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a))
    {P : Matrix (Fin g) (Fin g) R}
    (hP_eig : ∀ a : 𝓞 (cmCompositum F d), mE a * P = ρ a • P)
    (hP_comm : ∀ q : 𝒪.carrier, mD q * P = P * mD q)
    {q : 𝒪.carrier} (hq : MemQuatOrderIdeal 𝒪 u.asIdeal q) :
    mD q * P = 0 := by
  obtain ⟨s, hs_mem, rfl⟩ := hq
  let f : 𝒪.carrier →+ Matrix (Fin g) (Fin g) R := AddMonoidHom.mk' mD hmD_add
  change f (∑ p ∈ s, _) * P = 0
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  change mD (_ * p.2) * P = 0
  rw [hmD_mul, hmD_int, mul_assoc, hP_comm, ← mul_assoc, hP_eig, hu p.1 (hs_mem p hp),
    zero_smul, zero_mul]


end Lib.HilbertGalois.Carayol
