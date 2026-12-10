module

public import Lib.BrumerStark.Interface.RitterWeissDatum
public import Lib.BrumerStark.RitterWeiss.CocycleDuality
public import Lib.BrumerStark.RitterWeiss.MinusPlaces
public import Lib.BrumerStark.RitterWeiss.MinusPlacesLattice
public import Lib.BrumerStark.RitterWeiss.RichData
public import Lib.BrumerStark.RitterWeiss.RichLift
import Lib.BrumerStark.RitterWeiss.MinusRing
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Extension-Class Characterization of `∇_ℓ⁻` (DK Lemma 6.4 & Appendix A.5)

Proves `RitterWeissDatum.extensionClass` by combining:

1. `exists_extension_hom_of_local_coboundaries`: the homological reduction via
   `R ⊗ X_{H,Σ} ≃ ⨁_{v ∈ Sram} R / (g - 1 : g ∈ G_v)` (`MinusPlaces`) showing that matching
   local decomposition-group cocycles up to coboundaries produces `β : ∇_R →ₗ[R] Bp` completing
   the extension diagram.
2. `ritterWeiss_extensionClass`: combines `RichLift` (explicit place-difference lifts `xLift`
   in `∇`), `CocycleDuality` (`Φ : 𝔒 ⟶ B₀`), and `exists_extension_hom_of_local_coboundaries`
   to establish `RitterWeissDatum.extensionClass`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Pointwise

namespace Lib.BrumerStark.RitterWeiss

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

private def sumLin {R S M : Type*} [CommRing R] [Fintype S] [AddCommGroup M] [Module R M]
    (x : S → M) : (S → R) →ₗ[R] M where
  toFun f := ∑ v : S, f v • x v
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum]

/-- Homological reduction for `(P2)`: given a short exact sequence
`0 → Cl_R —incl_R→ ∇_R —proj_R→ X_R → 0` and `0 → B₀ —ι→ Bp —π→ B₁ → 0` over `R = ℤ_ℓ[G]⁻`, if
for every `v ∈ Sram` there exist lifts `x_v ∈ ∇_R` of `xbar_v` and `y_v ∈ Bp` of `γ(xbar_v)`
whose `G_{w_v}`-cocycles satisfy `(g - 1) · y_v = ι(α(c_v(g)))` where
`incl_R(c_v(g)) = (g - 1) · x_v`, then there exists `β : ∇_R →ₗ[R] Bp` with
`β ∘ incl_R = ι ∘ α` and `π ∘ β = γ ∘ proj_R`. -/
theorem exists_extension_hom_of_local_coboundaries
    (hℓ_odd : ℓ ≠ 2) (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (wFin : ∀ v : HeightOneSpectrum (𝓞 F),
      { w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal })
    (Nabla : Type) [AddCommGroup Nabla] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) Nabla]
    (incl : rayClassSModule F H S T →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] Nabla)
    (proj : Nabla →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] degreeZeroPlacesModule F H Finset.univ S)
    (hincl : Function.Injective incl) (hproj : Function.Surjective proj)
    (hex : Function.Exact incl proj)
    (B₀ Bp B₁ : Type) [AddCommGroup B₀] [Module (ellMinusGroupRing F H ℓ) B₀]
    [AddCommGroup Bp] [Module (ellMinusGroupRing F H ℓ) Bp]
    [AddCommGroup B₁] [Module (ellMinusGroupRing F H ℓ) B₁]
    (ι : B₀ →ₗ[ellMinusGroupRing F H ℓ] Bp) (π : Bp →ₗ[ellMinusGroupRing F H ℓ] B₁)
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hιπ : Function.Exact ι π)
    (α : ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rayClassSModule F H S T
      →ₗ[ellMinusGroupRing F H ℓ] B₀)
    (γ : ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
      degreeZeroPlacesModule F H Finset.univ S →ₗ[ellMinusGroupRing F H ℓ] B₁)
    (hloc : ∀ v : S,
      ∃ (xw : degreeZeroPlacesModule F H Finset.univ S)
        (xbar : ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
          degreeZeroPlacesModule F H Finset.univ S)
        (x_v : ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] Nabla)
        (y_v : Bp),
        IsPlaceDiff F H Finset.univ S (cmConjAut F H) (wFinAbove F H S wFin v) xw ∧
        (2 : ellMinusGroupRing F H ℓ) • xbar = (1 : ellMinusGroupRing F H ℓ) ⊗ₜ xw ∧
        proj.baseChange (ellMinusGroupRing F H ℓ) x_v = xbar ∧
        π y_v = γ xbar ∧
        ∀ g : MulAction.stabilizer (H ≃ₐ[F] H) (wFin v.1).1.asIdeal,
          ∃ c_g : ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rayClassSModule F H S T,
            incl.baseChange (ellMinusGroupRing F H ℓ) c_g =
              groupRingSMul (ellMinusGroupRing F H ℓ) g.1 x_v - x_v ∧
            groupRingSMul (ellMinusGroupRing F H ℓ) g.1 y_v - y_v = ι (α c_g)) :
    ∃ β : ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] Nabla
        →ₗ[ellMinusGroupRing F H ℓ] Bp,
      β ∘ₗ incl.baseChange (ellMinusGroupRing F H ℓ) = ι ∘ₗ α ∧
        π ∘ₗ β = γ ∘ₗ proj.baseChange (ellMinusGroupRing F H ℓ) := by
  let R := ellMinusGroupRing F H ℓ; let ZG := MonoidAlgebra ℤ (H ≃ₐ[F] H)
  let inclR := incl.baseChange R; let projR := proj.baseChange R
  have _ := hι; have _ := hπ
  have : Module.Flat ZG R := flat_ellMinusGroupRing ℓ F H hℓ_odd
  have hinclR : Function.Injective inclR := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap incl hincl
  have hprojR : Function.Surjective projR := LinearMap.baseChange_surjective R hproj
  have hexR : Function.Exact inclR projR := by
    rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
    exact lTensor_exact R hex hproj
  obtain ⟨e, he⟩ := exists_degreeZeroPlaces_baseChange_equiv ℓ F H hℓ_odd S wFin
  choose xw xbar x_v y_v hxw hxbar hx_v hy_v hc_v using hloc
  let p := sumLin (R := R) xbar; let liftN := sumLin (R := R) x_v; let liftB := sumLin (R := R) y_v
  have hproj_liftN : ∀ f, projR (liftN f) = p f := fun f ↦ by
    change projR (∑ v : S, f v • x_v v) = ∑ v : S, f v • xbar v
    rw [map_sum]; exact Finset.sum_congr rfl fun v _ ↦ by rw [map_smul, hx_v]
  have hπ_liftB : ∀ f, π (liftB f) = γ (p f) := fun f ↦ by
    change π (∑ v : S, f v • y_v v) = γ (∑ v : S, f v • xbar v)
    rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun v _ ↦ by rw [map_smul, map_smul, hy_v]
  have he_p : ∀ f (v : S),
      e (p f) v = Ideal.Quotient.mk (decompAugIdeal ℓ F H (wFin v.1).1) (f v) := fun f v ↦ by
    have hcomp := he v (xw v) (hxw v) (xbar v) (hxbar v)
    change e (∑ u : S, f u • xbar u) v = _
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single v]
    · rw [map_smul, Pi.smul_apply, hcomp.1, Algebra.smul_def, map_one, mul_one]; rfl
    · intro u _ huv
      rw [map_smul, Pi.smul_apply, (he u (xw u) (hxw u) (xbar u) (hxbar u)).2 v huv.symm, smul_zero]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hp_surj : Function.Surjective p := fun x ↦ by
    choose f hf using fun v : S ↦ Ideal.Quotient.mk_surjective (e x v)
    exact ⟨f, e.injective (funext fun v ↦ by rw [he_p, hf])⟩
  have hp_ker : ∀ f, p f = 0 → ∀ v : S, f v ∈ decompAugIdeal ℓ F H (wFin v.1).1 := fun f hf v ↦ by
    have h0 : e (p f) v = 0 := by rw [hf, map_zero, Pi.zero_apply]
    rwa [he_p, Ideal.Quotient.eq_zero_iff_mem] at h0
  have hker_lift : ∀ f, p f = 0 →
      ∃ c : R ⊗[ZG] rayClassSModule F H S T, inclR c = liftN f ∧ liftB f = ι (α c) := by
    intro f hf
    have hcoord : ∀ v : S, ∃ c : R ⊗[ZG] rayClassSModule F H S T,
        inclR c = f v • x_v v ∧ f v • y_v v = ι (α c) := fun v ↦ by
      let I_v : Ideal R :=
        { carrier := { r | ∃ c : R ⊗[ZG] rayClassSModule F H S T,
            inclR c = r • x_v v ∧ r • y_v v = ι (α c) }
          zero_mem' := ⟨0, by simp [map_zero]⟩
          add_mem' := fun {r₁ r₂} ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦
            ⟨c₁ + c₂, by rw [map_add, hc₁.1, hc₂.1, add_smul],
              by rw [add_smul, hc₁.2, hc₂.2, map_add, map_add]⟩
          smul_mem' := fun a {r} ⟨c, hc⟩ ↦
            ⟨a • c, by rw [map_smul, hc.1, smul_eq_mul, smul_smul],
              by rw [smul_eq_mul, ← smul_smul, hc.2, map_smul, map_smul]⟩ }
      have hle : decompAugIdeal ℓ F H (wFin v.1).1 ≤ I_v := by
        rw [decompAugIdeal, Ideal.span_le]
        rintro _ ⟨g, rfl⟩
        obtain ⟨c_g, hc_g1, hc_g2⟩ := hc_v v g
        exact ⟨c_g,
          by change inclR c_g = (algebraMap ZG R (MonoidAlgebra.single g.1 1) - 1) • x_v v
             rw [sub_smul, one_smul]; exact hc_g1,
          by change (algebraMap ZG R (MonoidAlgebra.single g.1 1) - 1) • y_v v = ι (α c_g)
             rw [sub_smul, one_smul]; exact hc_g2⟩
      exact hle (hp_ker f hf v)
    choose c_v hc_v1 hc_v2 using hcoord
    refine ⟨∑ v : S, c_v v, ?_, ?_⟩
    · rw [map_sum]; exact Finset.sum_congr rfl fun v _ ↦ hc_v1 v
    · change (∑ v : S, f v • y_v v) = ι (α (∑ v : S, c_v v))
      rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun v _ ↦ hc_v2 v
  let IsRep (z : R ⊗[ZG] Nabla) (c : R ⊗[ZG] rayClassSModule F H S T) (f : S → R) : Prop :=
    inclR c + liftN f = z
  have hex_rep : ∀ z, ∃ c f, IsRep z c f := fun z ↦ by
    obtain ⟨f, hf⟩ := hp_surj (projR z)
    obtain ⟨c, hc⟩ := (hexR (z - liftN f)).1 (by rw [map_sub, hproj_liftN, hf, sub_self])
    exact ⟨c, f, by dsimp [IsRep]; rw [hc, sub_add_cancel]⟩
  have hrep_uniq : ∀ z c₁ f₁ c₂ f₂, IsRep z c₁ f₁ → IsRep z c₂ f₂ →
      ι (α c₁) + liftB f₁ = ι (α c₂) + liftB f₂ := fun z c₁ f₁ c₂ f₂ h₁ h₂ ↦ by
    have hdiff : inclR (c₁ - c₂) = liftN (f₂ - f₁) := by
      dsimp [IsRep] at h₁ h₂; rw [map_sub, map_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr ((h₁.trans h₂.symm).trans (add_comm _ _))
    have hp0 : p (f₂ - f₁) = 0 := by
      rw [← hproj_liftN, ← hdiff]; exact (hexR (inclR (c₁ - c₂))).2 ⟨c₁ - c₂, rfl⟩
    obtain ⟨c_f, hc_f1, hc_f2⟩ := hker_lift (f₂ - f₁) hp0
    have hBeq : ι (α (c₁ - c₂)) = liftB (f₂ - f₁) := by
      rw [hinclR (hdiff.trans hc_f1.symm), hc_f2]
    rw [map_sub, map_sub, map_sub] at hBeq
    exact (sub_eq_sub_iff_add_eq_add.mp hBeq).trans (add_comm _ _)
  let βfun (z : R ⊗[ZG] Nabla) : Bp :=
    ι (α (hex_rep z).choose) + liftB (hex_rep z).choose_spec.choose
  have hβfun : ∀ z c f, IsRep z c f → βfun z = ι (α c) + liftB f := fun z c f hcf ↦
    hrep_uniq z _ _ c f (hex_rep z).choose_spec.choose_spec hcf
  let β : R ⊗[ZG] Nabla →ₗ[R] Bp :=
    { toFun := βfun
      map_add' := fun z₁ z₂ ↦ by
        obtain ⟨c₁, f₁, h₁⟩ := hex_rep z₁; obtain ⟨c₂, f₂, h₂⟩ := hex_rep z₂
        rw [hβfun _ _ _ (show IsRep (z₁ + z₂) (c₁ + c₂) (f₁ + f₂) by
            dsimp [IsRep] at h₁ h₂ ⊢; rw [map_add, map_add, add_add_add_comm, h₁, h₂]),
          hβfun _ _ _ h₁, hβfun _ _ _ h₂, map_add, map_add, map_add]; abel
      map_smul' := fun r z ↦ by
        obtain ⟨c, f, h⟩ := hex_rep z
        rw [RingHom.id_apply, hβfun _ _ _ (show IsRep (r • z) (r • c) (r • f) by
            dsimp [IsRep] at h ⊢; rw [map_smul, map_smul, ← smul_add, h]),
          hβfun _ _ _ h, map_smul, map_smul, map_smul, smul_add] }
  refine ⟨β, ?_, ?_⟩
  · ext c; change βfun (inclR c) = ι (α c)
    rw [hβfun _ c 0 (by simp [IsRep]), map_zero, add_zero]
  · ext z; obtain ⟨c, f, h⟩ := hex_rep z; change π (βfun z) = γ (projR z)
    rw [hβfun _ _ _ h, map_add, hπ_liftB, (hιπ (ι (α c))).2 ⟨α c, rfl⟩, zero_add]
    congr 1; dsimp [IsRep] at h
    rw [← h, map_add, hproj_liftN, (hexR (inclR c)).2 ⟨c, rfl⟩, zero_add]

private lemma exists_lift_isInDecompGroup
    {F H L : Type} [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] [IsGalois F H] [Field L] [NumberField L]
    [Algebra F L] [Algebra H L] [IsScalarTower F H L] [IsGalois F L]
    (w : HeightOneSpectrum (𝓞 H)) (Q : Ideal (𝓞 L))
    (hQ_prime : Q.IsPrime) (hQ_over : Q.LiesOver w.asIdeal)
    (g : MulAction.stabilizer (H ≃ₐ[F] H) w.asIdeal) :
    ∃ g_L : L ≃ₐ[F] L, IsInDecompGroup g_L Q ∧ AlgEquiv.restrictNormalHom H g_L = g.1 := by
  have : IsGalois H L := IsGalois.tower_top_of_isGalois F H L
  let σ : L ≃ₐ[F] L := g.1.liftNormal L
  have hσ : AlgEquiv.restrictNormalHom H σ = g.1 := g.1.restrict_liftNormal L
  let eσ := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let eg := MulSemiringAction.toRingEquiv (H ≃ₐ[F] H) (𝓞 H) g.1
  let Q' : Ideal (𝓞 L) := Ideal.comap eσ.symm.toRingHom Q
  have hmem_map {A : Type} [CommRing A] (e : A ≃+* A) (I : Ideal A) (x : A) :
      e.symm x ∈ I ↔ x ∈ Ideal.map e.toRingHom I :=
    ⟨fun hx ↦ e.apply_symm_apply x ▸ Ideal.mem_map_of_mem e.toRingHom hx, fun hx ↦ by
      obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hx
      simpa using hy⟩
  have hQ'_eq : Q' = Ideal.map eσ.toRingHom Q := Ideal.ext fun x ↦ hmem_map eσ Q x
  have heσ_alg : ∀ x : 𝓞 H,
      eσ.symm (algebraMap (𝓞 H) (𝓞 L) x) = algebraMap (𝓞 H) (𝓞 L) (eg.symm x) := fun x ↦ by
    apply Subtype.ext
    have hc := AlgEquiv.restrictNormal_commutes σ H (g.1.symm (x : H))
    rw [show σ.restrictNormal H = AlgEquiv.restrictNormalHom H σ from rfl, hσ,
      AlgEquiv.apply_symm_apply] at hc
    exact σ.symm_apply_eq.mpr hc
  have hQ'_over : Q'.LiesOver w.asIdeal := ⟨Ideal.ext fun x ↦ by
    have hfix : Ideal.map eg.toRingHom w.asIdeal = w.asIdeal := by
      change Ideal.map (MulSemiringAction.toRingHom (H ≃ₐ[F] H) (𝓞 H) g.1) w.asIdeal = w.asIdeal
      rw [← Ideal.pointwise_smul_def, MulAction.mem_stabilizer_iff.mp g.2]
    rw [Ideal.mem_comap, show Q' = Ideal.comap eσ.symm.toRingHom Q from rfl, Ideal.mem_comap,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, heσ_alg, ← Ideal.mem_comap,
      ← Ideal.under_def, ← hQ_over.over, hmem_map eg w.asIdeal x, hfix]⟩
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup w.asIdeal Q' Q (L ≃ₐ[H] L)
  refine ⟨(AlgEquiv.restrictScalars F τ) * σ, ?_, ?_⟩
  · change Ideal.map (RingOfIntegers.mapRingEquiv ((AlgEquiv.restrictScalars F τ) * σ).toRingEquiv).toRingHom Q = Q
    have hmap : (RingOfIntegers.mapRingEquiv ((AlgEquiv.restrictScalars F τ) * σ).toRingEquiv).toRingHom =
        (MulSemiringAction.toRingHom (L ≃ₐ[H] L) (𝓞 L) τ).comp eσ.toRingHom :=
      RingHom.ext fun _ ↦ rfl
    rw [hmap, ← Ideal.map_map, ← hQ'_eq, ← Ideal.pointwise_smul_def, hτ]
  · rw [map_mul, hσ, show AlgEquiv.restrictNormalHom H (AlgEquiv.restrictScalars F τ) = 1 from
      AlgEquiv.ext fun h ↦ (algebraMap H L).injective
        ((AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars F τ) H h).trans
          (τ.commutes h)), one_mul]

/-- **DK `(P2)` (Lemma 6.4 & Appendix A.5)**: proves the `extensionClass` field of
`RitterWeissDatum` for the Ritter–Weiss module of any `RichDiagram F H Sram D.T`. -/
theorem ritterWeiss_extensionClass (D : DKSData ℓ F H)
    (Sram : Finset (HeightOneSpectrum (𝓞 F))) (rd : RichDiagram F H Sram D.T)
    (B₀ Bp B₁ : Type) [AddCommGroup B₀] [Module (ellMinusGroupRing F H ℓ) B₀]
    [AddCommGroup Bp] [Module (ellMinusGroupRing F H ℓ) Bp]
    [AddCommGroup B₁] [Module (ellMinusGroupRing F H ℓ) B₁]
    (ι : B₀ →ₗ[ellMinusGroupRing F H ℓ] Bp) (π : Bp →ₗ[ellMinusGroupRing F H ℓ] B₁)
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hιπ : Function.Exact ι π)
    (α : ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rayClassSModule F H Sram D.T
      →ₗ[ellMinusGroupRing F H ℓ] B₀)
    (γ : ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
      degreeZeroPlacesModule F H Finset.univ Sram →ₗ[ellMinusGroupRing F H ℓ] B₁)
    (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [IsGalois F L] (κ : (L ≃ₐ[F] L) → B₀)
    (hκ_coc : ∀ σ τ : L ≃ₐ[F] L, κ (σ * τ) =
      κ σ + groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H σ) (κ τ))
    (hκ_frob : ∀ (τ : L ≃ₐ[H] L) (𝔓 : HeightOneSpectrum (𝓞 H))
      (h𝔓 : 𝔓.asIdeal ∈ integralIdealsPrimeTo (smoothingModulusT F H D.T)),
      𝔓 ∉ primesOverFinset F H Sram →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔓.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 H) Q →
        (∀ x : 𝓞 L, RingOfIntegers.mapRingEquiv τ.toRingEquiv x -
          x ^ Ideal.absNorm 𝔓.asIdeal ∈ Q) →
        κ (AlgEquiv.restrictScalars F τ) =
          α ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ rayClassSModuleClass F H Sram D.T 𝔓 h𝔓))
    (hκ_loc : ∀ (w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
        (Sram : Set (HeightOneSpectrum (𝓞 F)))))
      (xw : degreeZeroPlacesModule F H Finset.univ Sram),
      IsPlaceDiff F H Finset.univ Sram (cmConjAut F H) w xw →
      ∀ xbar : ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
          degreeZeroPlacesModule F H Finset.univ Sram,
        (2 : ellMinusGroupRing F H ℓ) • xbar = (1 : ellMinusGroupRing F H ℓ) ⊗ₜ xw →
        ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver w.1.asIdeal],
          ∃ y : Bp, π y = γ xbar ∧
            ∀ g : L ≃ₐ[F] L, IsInDecompGroup g Q →
              groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H g) y - y =
                ι (κ g)) :
    ∃ β : ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rd.rw.nabla.ρ.asModule
        →ₗ[ellMinusGroupRing F H ℓ] Bp,
      β ∘ₗ (Rep.equivalenceModuleMonoidAlgebra.functor.map rd.rw.clToNabla).hom.baseChange
          (ellMinusGroupRing F H ℓ) = ι ∘ₗ α ∧
        π ∘ₗ β = γ ∘ₗ (Rep.equivalenceModuleMonoidAlgebra.functor.map rd.rw.nablaToX).hom.baseChange
          (ellMinusGroupRing F H ℓ) := by
  let R := ellMinusGroupRing F H ℓ; let ZG := MonoidAlgebra ℤ (H ≃ₐ[F] H)
  have hu2 : IsUnit (2 : R) := isUnit_two_ellMinusGroupRing ℓ F H D.hℓ_odd
  let half : R := (hu2.unit⁻¹ : Rˣ)
  have h2half : (2 : R) * half = 1 := hu2.mul_val_inv
  obtain ⟨rl⟩ := exists_richLiftData F H rd
  obtain ⟨Φ, hΦ_incl, hΦ_loc⟩ :=
    exists_splittingHom_of_cocycle ℓ F H D Sram rd B₀ α L κ hκ_coc hκ_frob
  let incl := (Rep.equivalenceModuleMonoidAlgebra.functor.map rd.rw.clToNabla).hom
  let proj := (Rep.equivalenceModuleMonoidAlgebra.functor.map rd.rw.nablaToX).hom
  refine exists_extension_hom_of_local_coboundaries ℓ F H D.hℓ_odd Sram D.T rd.top.wFin
    rd.rw.nabla.ρ.asModule incl proj
    ((Rep.mono_iff_injective rd.rw.clToNabla).1 rd.rw.p1_shortExact.mono_f)
    ((Rep.epi_iff_surjective rd.rw.nablaToX).1 rd.rw.p1_shortExact.epi_g)
    ((Rep.exact_iff_function_exact _).1 rd.rw.p1_shortExact.exact)
    B₀ Bp B₁ ι π hι hπ hιπ α γ fun v ↦ ?_
  let w := wFinAbove F H Sram rd.top.wFin v
  let xw := (TauCeti.augmentationSubrepresentation ℤ (H ≃ₐ[F] H)
    (PlacesAbove F H Finset.univ Sram)).toRepresentation.asModuleEquiv.symm
    (rd.rw.nablaToX.hom (rl.xLift v))
  let x_v : R ⊗[ZG] rd.rw.nabla.ρ.asModule :=
    half ⊗ₜ (rd.rw.nabla.ρ.asModuleEquiv.symm (rl.xLift v))
  let xbar : R ⊗[ZG] degreeZeroPlacesModule F H Finset.univ Sram := half ⊗ₜ xw
  have hxbar : (2 : R) • xbar = (1 : R) ⊗ₜ xw := by
    change (2 : R) • (half ⊗ₜ[ZG] xw) = (1 : R) ⊗ₜ[ZG] xw
    rw [TensorProduct.smul_tmul', smul_eq_mul, h2half]
  obtain ⟨Q_spec, hQ_spec⟩ := HeightOneSpectrum.under_surjective (𝓞 H) (𝓞 L) (rd.top.wFin v.1).1
  let Q := Q_spec.asIdeal; have hQ_prime : Q.IsPrime := Q_spec.isPrime
  have hQ_over : Q.LiesOver (rd.top.wFin v.1).1.asIdeal :=
    HeightOneSpectrum.under_eq_iff_liesOver.mp hQ_spec
  obtain ⟨y₀, hy₀_π, hy₀_coc⟩ := @hκ_loc w xw (rl.nablaToX_xLift v) xbar hxbar Q hQ_prime hQ_over
  have hker_loc : ∀ g : L ≃ₐ[F] L, IsInDecompGroup g Q →
      AlgEquiv.restrictNormalHom H g = 1 → κ g = 0 := fun g hg h1 ↦ hι <| by
    rw [map_zero, ← hy₀_coc g hg, h1, groupRingSMul,
      show (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ)) = 1 from rfl, map_one, one_smul,
      sub_self]
  obtain ⟨b_v, hb_v⟩ := @hΦ_loc v Q hQ_prime hQ_over hker_loc
  let b_inf : B₀ := Φ.hom ((rd.top.ψInf rl.vInf).hom rl.uInf)
  let y_v : Bp := y₀ + ι (b_v + half • b_inf)
  refine ⟨xw, xbar, x_v, y_v, rl.nablaToX_xLift v, hxbar, rfl, ?_, ?_⟩
  · change π (y₀ + ι (b_v + half • b_inf)) = γ xbar
    rw [map_add, hy₀_π, (hιπ _).2 ⟨_, rfl⟩, add_zero]
  · intro g
    let := (rd.top.wFin v.1).2; let := infPlaceOver_liesOver F H (rd.top.wInf rl.vInf)
    let u_g := Rep.splittingModuleMk (localUnitsRep (F := F) (H := H) v.1 (rd.top.wFin v.1).1)
      (localFundamentalClass (F := F) (H := H) v.1 (rd.top.wFin v.1).1)
      (TauCeti.AugmentationIdeal.singleSub ℤ _ 1
        (HeightOneSpectrum.decompositionHom v.1 (rd.top.wFin v.1).1 g)) 0
    have hu_g : (Rep.splittingModuleProj _ _).hom u_g =
        TauCeti.AugmentationIdeal.singleSub ℤ _ 1
          (HeightOneSpectrum.decompositionHom v.1 (rd.top.wFin v.1).1 g) := by
      change Rep.splittingModuleProj _ _ u_g = _
      rw [Rep.splittingModuleProj_apply, Rep.splittingModuleEquiv_mk]
    obtain ⟨c_g, hc_g_split, hc_g_nabla⟩ := rl.xLift_coboundary v g u_g hu_g
    let c_g_R : R ⊗[ZG] rayClassSModule F H Sram D.T :=
      half ⊗ₜ ((rayClassSRep F H Sram D.T).asModuleEquiv.symm
        (Additive.ofMul (ideleClassToRayClassSHom F H Sram D.T c_g.toMul)))
    refine ⟨c_g_R, ?_, ?_⟩
    · have hsmul_tmul : ∀ (a : H ≃ₐ[F] H) (m : rd.rw.nabla.V),
          groupRingSMul R a (half ⊗ₜ[ZG] (rd.rw.nabla.ρ.asModuleEquiv.symm m)) =
            half ⊗ₜ[ZG] (rd.rw.nabla.ρ.asModuleEquiv.symm (rd.rw.nabla.ρ a m)) := fun a m ↦ by
        rw [groupRingSMul, TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def,
          TensorProduct.smul_tmul]
        congr 1; apply rd.rw.nabla.ρ.asModuleEquiv.injective
        rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one,
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      change half ⊗ₜ[ZG] (rd.rw.nabla.ρ.asModuleEquiv.symm
          (rd.rw.clToNabla.hom (Additive.ofMul (ideleClassToRayClassSHom F H Sram D.T c_g.toMul)))) =
        groupRingSMul R g.1 x_v - x_v
      rw [hc_g_nabla, hsmul_tmul, ← TensorProduct.tmul_sub, ← map_sub]
    · obtain ⟨g_L, hg_L, hg_L_res⟩ :=
        exists_lift_isInDecompGroup (rd.top.wFin v.1).1 Q hQ_prime hQ_over g
      have hΦ_v := hb_v g_L hg_L u_g (by convert hu_g)
      rw [hg_L_res] at hΦ_v
      have hΦ_c : Φ.hom ((globalSplittingModule F H).ρ (cmConjAut F H) ((rd.top.ψFin v.1).hom u_g)) =
          -Φ.hom ((rd.top.ψFin v.1).hom u_g) := by
        rw [Rep.hom_comm_apply]; change groupRingSMul R (cmConjAut F H) _ = _
        rw [groupRingSMul, algebraMap_cmConjAut_ellMinusGroupRing, neg_one_smul]
      have hΦ_inf : Φ.hom ((globalSplittingModule F H).ρ g.1 ((rd.top.ψInf rl.vInf).hom rl.uInf)) =
          groupRingSMul R g.1 b_inf := Rep.hom_comm_apply Φ g.1 _
      have hα_cR : α c_g_R = half • ((2 : R) • Φ.hom ((rd.top.ψFin v.1).hom u_g) +
          (groupRingSMul R g.1 b_inf - b_inf)) := by
        have hc_eq : c_g_R = half • ((1 : R) ⊗ₜ[ZG] (rayClassSRep F H Sram D.T).asModuleEquiv.symm
            (Additive.ofMul (ideleClassToRayClassSHom F H Sram D.T c_g.toMul))) := by
          change half ⊗ₜ[ZG] _ = half • ((1 : R) ⊗ₜ[ZG] _)
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hc_eq, map_smul, ← hΦ_incl c_g, hc_g_split, map_add, map_sub, map_sub, hΦ_c, hΦ_inf,
          sub_neg_eq_add, ← two_smul R]
      have hy0_g : groupRingSMul R g.1 y₀ - y₀ = ι (κ g_L) := hg_L_res ▸ hy₀_coc g_L hg_L
      have hlin : groupRingSMul R g.1 (ι (b_v + half • b_inf)) - ι (b_v + half • b_inf) =
          ι (groupRingSMul R g.1 b_v - b_v + half • (groupRingSMul R g.1 b_inf - b_inf)) := by
        simp only [groupRingSMul, ← map_smul, ← map_sub]
        congr 1; rw [smul_add, smul_sub, smul_smul, mul_comm _ half, ← smul_smul]; abel
      have hlhs : groupRingSMul R g.1 y_v - y_v =
          ι (κ g_L + (groupRingSMul R g.1 b_v - b_v +
            half • (groupRingSMul R g.1 b_inf - b_inf))) := by
        change (algebraMap ZG R (MonoidAlgebra.single g.1 1)) • (y₀ + ι (b_v + half • b_inf)) -
          (y₀ + ι (b_v + half • b_inf)) = _
        rw [smul_add, show (algebraMap ZG R (MonoidAlgebra.single g.1 1)) • y₀ = ι (κ g_L) + y₀ from
          eq_add_of_sub_eq hy0_g, add_sub_add_comm, add_sub_cancel_right]
        exact (congrArg (ι (κ g_L) + ·) hlin).trans (map_add _ _ _).symm
      have hrhs : ι (α c_g_R) =
          ι (κ g_L + (groupRingSMul R g.1 b_v - b_v +
            half • (groupRingSMul R g.1 b_inf - b_inf))) := by
        congr 1
        rw [hα_cR, smul_add, hΦ_v, smul_add, smul_add, ← smul_assoc, ← smul_assoc, smul_eq_mul,
          show half * (2 : R) = 1 from mul_comm half 2 ▸ h2half]
        simp only [one_smul, add_assoc]; rfl
      exact hlhs.trans hrhs.symm

end Lib.BrumerStark.RitterWeiss
