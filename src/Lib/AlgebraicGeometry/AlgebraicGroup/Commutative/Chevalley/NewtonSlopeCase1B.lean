module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.FormalCocycle
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Subcase 1b of Brion's Lemma 4.3.1 (`NewtonSlopeCase1B`)

If `γ : Spec K((t)) ⟶ G` satisfies `γ(λ t) · γ(t)⁻¹ ∈ U(K⟦t⟧)_η` for cofinitely many `λ ∈ Kˣ`,
then `γ` extends to a `K`-morphism `Spec K⟦t⟧ ⟶ G` (`exists_powerSeries_extension_of_cofinite_cocycle`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj
open scoped CategoryTheory.MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

private lemma rescaleAlgHom_apply {K : Type*} [CommRing K] (r : K) (f : PowerSeries K) :
    PowerSeries.rescaleAlgHom r f = PowerSeries.rescale r f := by
  rw [PowerSeries.rescale_eq]; exact MvPowerSeries.rescaleAlgHom_apply _ _

private lemma ofPowerSeries_comp_algebraMap (K : Type) [Field K] :
    (HahnSeries.ofPowerSeries ℤ K : PowerSeries K →+* LaurentSeries K).comp
        (algebraMap K (PowerSeries K)) =
      algebraMap K (LaurentSeries K) :=
  RingHom.ext fun c ↦ by
    simp [HahnSeries.algebraMap_apply', HahnSeries.ofPowerSeries_C]

instance instIsOverSpecMapOfPowerSeries (K : Type) [Field K] :
    (Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ K :
      PowerSeries K →+* LaurentSeries K))).IsOver (Spec (CommRingCat.of K)) where
  comp_over := by
    rw [specOverSpec_over, specOverSpec_over]
    change Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ K :
        PowerSeries K →+* LaurentSeries K)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (PowerSeries K))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (LaurentSeries K)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ofPowerSeries_comp_algebraMap]

instance instIsOverSpecMapOfPowerSeriesComp {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (ψ : A →ₐ[K] PowerSeries K) :
    (Spec.map (CommRingCat.ofHom ((HahnSeries.ofPowerSeries ℤ K).comp ψ.toRingHom))).IsOver
      (Spec (CommRingCat.of K)) where
  comp_over := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, specOverSpec_over, specOverSpec_over]
    change Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ K :
        PowerSeries K →+* LaurentSeries K)) ≫
      (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K A))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (LaurentSeries K)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show ψ.toRingHom.comp (algebraMap K A) = algebraMap K (PowerSeries K) from
        RingHom.ext fun c ↦ ψ.commutes c,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ofPowerSeries_comp_algebraMap]

section Helpers

private lemma over_comp_inv {S : Scheme} {X Y G : Over S} [GrpObj G] (f : X ⟶ Y) (g : Y ⟶ G) :
    f ≫ g⁻¹ = (f ≫ g)⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv, ← MonObj.comp_mul, inv_mul_cancel, comp_one]

private lemma over_mul_comm {S : Scheme} {X G : Over S} [GrpObj G] [IsCommMonObj G]
    (a b : X ⟶ G) : a * b = b * a := by
  change lift a b ≫ μ[G] = lift b a ≫ μ[G]
  rw [← show lift b a ≫ (β_ G G).hom = lift a b by apply CartesianMonoidalCategory.hom_ext <;> simp,
    Category.assoc, IsCommMonObj.mul_comm]

private lemma ofPowerSeries_comp_rescaleAlgHom {K : Type} [Field K] (r : Kˣ) :
    (HahnSeries.ofPowerSeries ℤ K : PowerSeries K →+* LaurentSeries K).comp
        (PowerSeries.rescaleAlgHom (r : K)).toRingHom =
      (scaleLaurentSeries r).toRingHom.comp (HahnSeries.ofPowerSeries ℤ K) := by
  ext f n
  rcases n with m | m
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff, scaleLaurentSeries_coeff,
      rescaleAlgHom_apply, PowerSeries.coeff_rescale]
    simp
  · dsimp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [scaleLaurentSeries_coeff, HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_notin_image_support, HahnSeries.embDomain_notin_image_support,
      mul_zero] <;>
    · rintro ⟨k, _, hk⟩
      change (k : ℤ) = Int.negSucc m at hk
      omega

private lemma ofPowerSeries_injective {K : Type} [Field K] :
    Function.Injective (HahnSeries.ofPowerSeries ℤ K : PowerSeries K →+* LaurentSeries K) := by
  intro f g h
  ext n
  simpa using congrArg (fun s : LaurentSeries K ↦ s.coeff (n : ℤ)) h

private lemma scaleLaurentSeries_mul {K : Type} [Field K] (a b : Kˣ) :
    scaleLaurentSeries (a * b) = (scaleLaurentSeries b).comp (scaleLaurentSeries a) := by
  ext f n
  simp only [AlgHom.coe_comp, Function.comp_apply, scaleLaurentSeries_coeff, Units.val_mul,
    mul_zpow]
  ring

private lemma spec_asOver_comp {K A B C : Type} [Field K] [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]
    (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) :
    (Spec.map (CommRingCat.ofHom ψ.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫
      (Spec.map (CommRingCat.ofHom φ.toRingHom)).asOver (Spec (CommRingCat.of K)) =
    (Spec.map (CommRingCat.ofHom (ψ.comp φ).toRingHom)).asOver (Spec (CommRingCat.of K)) := by
  ext1
  change Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) =
    Spec.map (CommRingCat.ofHom (ψ.comp φ).toRingHom)
  rw [← Spec.map_comp]
  rfl

end Helpers

theorem exists_powerSeries_extension_of_cofinite_cocycle
    {K : Type} [Field K] [IsAlgClosed K]
    {G : Over (Spec (CommRingCat.of K))} [GrpObj G] [IsCommMonObj G] [IsSeparated G.hom]
    {R_U : Type} [CommRing R_U] [Algebra K R_U]
    (ε_U : R_U →ₐ[K] K)
    (ι_U : (Spec (CommRingCat.of R_U)).asOver (Spec (CommRingCat.of K)) ⟶ G)
    [IsOpenImmersion ι_U.left]
    (γ : (Spec (CommRingCat.of (LaurentSeries K))).asOver (Spec (CommRingCat.of K)) ⟶ G)
    (g : ℕ) (F : FormalPowerSeriesGroup g K)
    (evalPt : { y : Fin g → PowerSeries K // ∀ i, (y i).constantCoeff = 0 } →
      { ψ : R_U →ₐ[K] PowerSeries K // PowerSeries.constantCoeff.comp ψ.toRingHom = ε_U.toRingHom })
    (heval_bij : Function.Bijective evalPt)
    (heval_mul : ∀ x y,
      (Spec.map (CommRingCat.ofHom (evalPt ⟨F.add x.1 y.1, F.add_constantCoeff_zero x.1 y.1 x.2 y.2⟩).1.toRingHom)).asOver
        (Spec (CommRingCat.of K)) ≫ ι_U =
      ((Spec.map (CommRingCat.ofHom (evalPt x).1.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U) *
      ((Spec.map (CommRingCat.ofHom (evalPt y).1.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U))
    (heval_rescale : ∀ (r : K) (y : { y : Fin g → PowerSeries K // ∀ i, (y i).constantCoeff = 0 }),
      (evalPt ⟨fun i ↦ PowerSeries.rescale r (y.1 i), fun i ↦ by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]; simp [y.2 i]⟩).1 =
      (PowerSeries.rescaleAlgHom r).comp (evalPt y).1)
    (S_bad : Finset Kˣ)
    (hcofin : ∀ lam : Kˣ, lam ∉ S_bad →
      ∃ ψ : R_U →ₐ[K] PowerSeries K,
        PowerSeries.constantCoeff.comp ψ.toRingHom = ε_U.toRingHom ∧
        (Spec.map (CommRingCat.ofHom ((HahnSeries.ofPowerSeries ℤ K).comp ψ.toRingHom))).asOver (Spec (CommRingCat.of K)) ≫ ι_U =
        ((Spec.map (CommRingCat.ofHom (scaleLaurentSeries lam).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ γ) * γ⁻¹) :
    ∃ g_ext : (Spec (CommRingCat.of (PowerSeries K))).asOver (Spec (CommRingCat.of K)) ⟶ G,
      (Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ K : PowerSeries K →+* LaurentSeries K))).asOver
        (Spec (CommRingCat.of K)) ≫ g_ext = γ := by
  classical
  let S := Spec (CommRingCat.of K)
  let j_PS : (Spec (CommRingCat.of (LaurentSeries K))).asOver S ⟶
      (Spec (CommRingCat.of (PowerSeries K))).asOver S :=
    (Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ K : PowerSeries K →+* LaurentSeries K))).asOver S
  let scL (r : Kˣ) : (Spec (CommRingCat.of (LaurentSeries K))).asOver S ⟶
      (Spec (CommRingCat.of (LaurentSeries K))).asOver S :=
    (Spec.map (CommRingCat.ofHom (scaleLaurentSeries r).toRingHom)).asOver S
  let rescaleSub (r : K) (y : { y : Fin g → PowerSeries K // ∀ i, (y i).constantCoeff = 0 }) :
      { y : Fin g → PowerSeries K // ∀ i, (y i).constantCoeff = 0 } :=
    ⟨fun i ↦ PowerSeries.rescale r (y.1 i), fun i ↦ by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]; simp [y.2 i]⟩
  let addSub (x y : { y : Fin g → PowerSeries K // ∀ i, (y i).constantCoeff = 0 }) :
      { y : Fin g → PowerSeries K // ∀ i, (y i).constantCoeff = 0 } :=
    ⟨F.add x.1 y.1, F.add_constantCoeff_zero x.1 y.1 x.2 y.2⟩
  let pt_ps (y : { y : Fin g → PowerSeries K // ∀ i, (y i).constantCoeff = 0 }) :
      (Spec (CommRingCat.of (PowerSeries K))).asOver S ⟶ G :=
    (Spec.map (CommRingCat.ofHom (evalPt y).1.toRingHom)).asOver S ≫ ι_U
  have hpt_laur (y : { y : Fin g → PowerSeries K // ∀ i, (y i).constantCoeff = 0 }) :
      j_PS ≫ pt_ps y =
        (Spec.map (CommRingCat.ofHom ((HahnSeries.ofPowerSeries ℤ K).comp (evalPt y).1.toRingHom))).asOver S ≫
          ι_U := by
    rw [← Category.assoc]
    congr 1
    ext1
    change Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ K :
        PowerSeries K →+* LaurentSeries K)) ≫ Spec.map (CommRingCat.ofHom (evalPt y).1.toRingHom) =
      Spec.map (CommRingCat.ofHom ((HahnSeries.ofPowerSeries ℤ K).comp (evalPt y).1.toRingHom))
    rw [← Spec.map_comp]
    rfl
  have hsc_pt (r : Kˣ) (y : { y : Fin g → PowerSeries K // ∀ i, (y i).constantCoeff = 0 }) :
      scL r ≫ j_PS ≫ pt_ps y = j_PS ≫ pt_ps (rescaleSub (r : K) y) := by
    rw [hpt_laur, hpt_laur, heval_rescale, ← Category.assoc]
    congr 1
    ext1
    change Spec.map (CommRingCat.ofHom (scaleLaurentSeries r).toRingHom) ≫
        Spec.map (CommRingCat.ofHom ((HahnSeries.ofPowerSeries ℤ K).comp (evalPt y).1.toRingHom)) =
      Spec.map (CommRingCat.ofHom ((HahnSeries.ofPowerSeries ℤ K).comp
        ((PowerSeries.rescaleAlgHom (r : K)).comp (evalPt y).1).toRingHom))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext a n
    exact congrArg (fun s : LaurentSeries K ↦ s.coeff n)
      (DFunLike.congr_fun (ofPowerSeries_comp_rescaleAlgHom r) ((evalPt y).1 a)).symm
  have hsc_mul (a b : Kˣ) : scL b ≫ scL a = scL (a * b) :=
    (spec_asOver_comp (scaleLaurentSeries a) (scaleLaurentSeries b)).trans <| by
      rw [← scaleLaurentSeries_mul]
  have hall : ∀ lam : Kˣ, ∃ ψ : R_U →ₐ[K] PowerSeries K,
      PowerSeries.constantCoeff.comp ψ.toRingHom = ε_U.toRingHom ∧
      (Spec.map (CommRingCat.ofHom ((HahnSeries.ofPowerSeries ℤ K).comp ψ.toRingHom))).asOver S ≫ ι_U =
        (scL lam ≫ γ) * γ⁻¹ := by
    intro lam
    let T : Finset K :=
      insert 0 (S_bad.image Units.val ∪ S_bad.image (fun s : Kˣ ↦ ((s⁻¹ * lam : Kˣ) : K)))
    obtain ⟨x, hxT⟩ := Infinite.exists_notMem_finset T
    let mu : Kˣ := Units.mk0 x (fun h0 ↦ hxT (h0 ▸ Finset.mem_insert_self 0 _))
    have hmu_bad : mu ∉ S_bad := fun h ↦ hxT (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨mu, h, rfl⟩)))
    have hlam1_bad : lam * mu⁻¹ ∉ S_bad := fun h ↦ hxT (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨lam * mu⁻¹, h, by simp [mu]⟩)))
    obtain ⟨ψ₁, hψ₁_c, hψ₁_eq⟩ := hcofin (lam * mu⁻¹) hlam1_bad
    obtain ⟨ψ₂, hψ₂_c, hψ₂_eq⟩ := hcofin mu hmu_bad
    obtain ⟨x₁, hx₁⟩ := heval_bij.2 ⟨ψ₁, hψ₁_c⟩
    obtain ⟨x₂, hx₂⟩ := heval_bij.2 ⟨ψ₂, hψ₂_c⟩
    let y := addSub (rescaleSub (mu : K) x₁) x₂
    refine ⟨(evalPt y).1, (evalPt y).2, ?_⟩
    rw [← hpt_laur y, show pt_ps y = pt_ps (rescaleSub (mu : K) x₁) * pt_ps x₂ from heval_mul _ _,
      MonObj.comp_mul, ← hsc_pt mu x₁, hpt_laur x₁, hpt_laur x₂, hx₁, hx₂, hψ₁_eq, hψ₂_eq,
      MonObj.comp_mul, over_comp_inv, ← Category.assoc, hsc_mul (lam * mu⁻¹) mu,
      inv_mul_cancel_right, _root_.mul_assoc, inv_mul_cancel_left]
  choose ψ hψ_c hψ_eq using hall
  choose H_sub hH_eq using fun lam : Kˣ ↦ heval_bij.2 ⟨ψ lam, hψ_c lam⟩
  have hH_laur (lam : Kˣ) : j_PS ≫ pt_ps (H_sub lam) = (scL lam ≫ γ) * γ⁻¹ := by
    rw [hpt_laur, hH_eq lam]; exact hψ_eq lam
  have hι_mono : Mono ι_U := Over.mono_of_mono_left ι_U
  have hcoc : ∀ lam mu : Kˣ,
      (H_sub (lam * mu)).1 = F.add (fun i ↦ PowerSeries.rescale (mu : K) ((H_sub lam).1 i)) (H_sub mu).1 := by
    intro lam mu
    have h_eq : j_PS ≫ pt_ps (H_sub (lam * mu)) =
        j_PS ≫ pt_ps (addSub (rescaleSub (mu : K) (H_sub lam)) (H_sub mu)) := by
      rw [hH_laur (lam * mu), show pt_ps (addSub _ _) =
          pt_ps (rescaleSub (mu : K) (H_sub lam)) * pt_ps (H_sub mu) from heval_mul _ _,
        MonObj.comp_mul, ← hsc_pt mu (H_sub lam), hH_laur lam, hH_laur mu,
        MonObj.comp_mul, over_comp_inv, ← Category.assoc, hsc_mul lam mu,
        _root_.mul_assoc, inv_mul_cancel_left]
    rw [hpt_laur, hpt_laur, cancel_mono ι_U] at h_eq
    have hspec : CommRingCat.ofHom ((HahnSeries.ofPowerSeries ℤ K).comp (evalPt (H_sub (lam * mu))).1.toRingHom) =
        CommRingCat.ofHom ((HahnSeries.ofPowerSeries ℤ K).comp
          (evalPt (addSub (rescaleSub (mu : K) (H_sub lam)) (H_sub mu))).1.toRingHom) :=
      Quiver.Hom.op_inj (Scheme.Spec.map_injective (congrArg Over.Hom.left h_eq))
    have hring : ∀ r : R_U,
        (evalPt (H_sub (lam * mu))).1 r =
          (evalPt (addSub (rescaleSub (mu : K) (H_sub lam)) (H_sub mu))).1 r :=
      fun r ↦ ofPowerSeries_injective (RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hspec) r)
    exact congrArg Subtype.val (heval_bij.1 (Subtype.ext (AlgHom.ext hring)))
  obtain ⟨w, hw0, hw_coc⟩ :=
    exists_powerSeries_eq_of_mul_cocycle F (fun lam ↦ (H_sub lam).1) (fun lam ↦ (H_sub lam).2) hcoc
  let w_sub : { y : Fin g → PowerSeries K // ∀ i, (y i).constantCoeff = 0 } := ⟨w, hw0⟩
  let w_ps := pt_ps w_sub
  let w_laur := j_PS ≫ w_ps
  let δ : (Spec (CommRingCat.of (LaurentSeries K))).asOver S ⟶ G := γ * w_laur⁻¹
  have hδ_inv : ∀ lam : Kˣ, scL lam ≫ δ = δ := fun lam ↦ by
    have hw_sc : scL lam ≫ w_laur = ((scL lam ≫ γ) * γ⁻¹) * w_laur := by
      dsimp only [w_laur]
      rw [hsc_pt lam w_sub,
        show rescaleSub (lam : K) w_sub = addSub (H_sub lam) w_sub from
          Subtype.ext (hw_coc lam).symm,
        show pt_ps (addSub (H_sub lam) w_sub) = pt_ps (H_sub lam) * w_ps from heval_mul _ _,
        MonObj.comp_mul, hH_laur lam]
    dsimp only [δ]
    rw [MonObj.comp_mul, over_comp_inv, hw_sc, mul_inv_rev, mul_inv_rev, inv_inv,
      over_mul_comm w_laur⁻¹ (γ * (scL lam ≫ γ)⁻¹),
      congrArg (· * w_laur⁻¹) (over_mul_comm γ (scL lam ≫ γ)⁻¹),
      ← _root_.mul_assoc, ← _root_.mul_assoc, mul_inv_cancel, _root_.one_mul]
  let pt : PrimeSpectrum (LaurentSeries K) := IsLocalRing.closedPoint (LaurentSeries K)
  let i_cov := G.left.affineCover.idx (δ.left pt)
  let X_W := G.left.affineCover.X i_cov
  let f_W : X_W ⟶ G.left := G.left.affineCover.f i_cov
  have hrange : Set.range δ.left ⊆ Set.range f_W := by
    rintro _ ⟨z, rfl⟩
    let z' : PrimeSpectrum (LaurentSeries K) := z
    have hz : z' = pt := Subsingleton.elim z' pt
    change δ.left z' ∈ Set.range f_W
    rw [hz]
    exact G.left.affineCover.covers (δ.left pt)
  let δ_W : Spec (CommRingCat.of (LaurentSeries K)) ⟶ X_W := IsOpenImmersion.lift f_W δ.left hrange
  have hδ_W : δ_W ≫ f_W = δ.left := IsOpenImmersion.lift_fac f_W δ.left hrange
  obtain ⟨φ_W, hφ_W⟩ := Spec.map_surjective (δ_W ≫ X_W.isoSpec.hom)
  obtain ⟨ι_K, hι_K⟩ := Spec.map_surjective (X_W.isoSpec.inv ≫ f_W ≫ G.hom)
  have hι_φ : ι_K ≫ φ_W = CommRingCat.ofHom (algebraMap K (LaurentSeries K)) := by
    apply Quiver.Hom.op_inj
    apply Scheme.Spec.map_injective
    change Spec.map (ι_K ≫ φ_W) = Spec.map (CommRingCat.ofHom (algebraMap K (LaurentSeries K)))
    rw [Spec.map_comp, hφ_W, hι_K, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, hδ_W]
    exact (Over.w δ).trans specOverSpec_over
  have hφ_inv : ∀ (lam : Kˣ) (r : Γ(X_W, ⊤)), scaleLaurentSeries lam (φ_W.hom r) = φ_W.hom r := by
    intro lam r
    have hδW_inv : Spec.map (CommRingCat.ofHom (scaleLaurentSeries lam).toRingHom) ≫ δ_W = δ_W := by
      apply (cancel_mono f_W).mp
      rw [Category.assoc, hδ_W]
      exact congrArg Over.Hom.left (hδ_inv lam)
    have hspec : φ_W ≫ CommRingCat.ofHom (scaleLaurentSeries lam).toRingHom = φ_W := by
      apply Quiver.Hom.op_inj
      apply Scheme.Spec.map_injective
      change Spec.map (φ_W ≫ CommRingCat.ofHom (scaleLaurentSeries lam).toRingHom) = Spec.map φ_W
      rw [Spec.map_comp, hφ_W, ← Category.assoc, hδW_inv]
    exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hspec) r
  have hconst (r : Γ(X_W, ⊤)) :
      φ_W.hom r = algebraMap K (LaurentSeries K) ((φ_W.hom r).coeff 0) :=
    laurentSeries_invariant_eq_const _ fun lam ↦ hφ_inv lam r
  have halg_inj : Function.Injective (algebraMap K (LaurentSeries K)) :=
    (algebraMap K (LaurentSeries K)).injective
  let c₀ : Γ(X_W, ⊤) →+* K :=
    { toFun := fun r ↦ (φ_W.hom r).coeff 0
      map_one' := halg_inj (by rw [← hconst 1, map_one, map_one])
      map_mul' := fun a b ↦ halg_inj (by rw [← hconst (a * b), map_mul, map_mul]; nth_rw 1 [hconst a, hconst b])
      map_zero' := halg_inj (by rw [← hconst 0, map_zero, map_zero])
      map_add' := fun a b ↦ halg_inj (by rw [← hconst (a + b), map_add, map_add]; nth_rw 1 [hconst a, hconst b]) }
  have hc₀_ι : ∀ x : K, c₀ (ι_K.hom x) = x := fun x ↦
    halg_inj (by
      change algebraMap K (LaurentSeries K) ((φ_W.hom (ι_K.hom x)).coeff 0) = _
      rw [← hconst (ι_K.hom x), ← RingHom.comp_apply, ← CommRingCat.hom_comp, hι_φ]; rfl)
  let ψ_ps : Γ(X_W, ⊤) →+* PowerSeries K := (algebraMap K (PowerSeries K)).comp c₀
  let δ_ps : (Spec (CommRingCat.of (PowerSeries K))).asOver S ⟶ G :=
    Over.homMk (Spec.map (CommRingCat.ofHom ψ_ps) ≫ X_W.isoSpec.inv ≫ f_W) <|
      (by
        rw [Category.assoc, Category.assoc, ← hι_K, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; ext x
        simp [ψ_ps, hc₀_ι x] :
          (Spec.map (CommRingCat.ofHom ψ_ps) ≫ X_W.isoSpec.inv ≫ f_W) ≫ G.hom =
            Spec.map (CommRingCat.ofHom (algebraMap K (PowerSeries K)))).trans
        specOverSpec_over.symm
  have hδ_ext : j_PS ≫ δ_ps = δ := by
    ext1
    change Spec.map (CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ K :
        PowerSeries K →+* LaurentSeries K)) ≫ Spec.map (CommRingCat.ofHom ψ_ps) ≫
      X_W.isoSpec.inv ≫ f_W = δ.left
    rw [← Category.assoc, ← Spec.map_comp, show CommRingCat.ofHom ψ_ps ≫
        CommRingCat.ofHom (HahnSeries.ofPowerSeries ℤ K : PowerSeries K →+* LaurentSeries K) =
        φ_W from CommRingCat.hom_ext (RingHom.ext fun r ↦ by
      change HahnSeries.ofPowerSeries ℤ K (algebraMap K (PowerSeries K) (c₀ r)) = φ_W.hom r
      rw [← RingHom.comp_apply, ofPowerSeries_comp_algebraMap]
      exact (hconst r).symm)]
    rw [hφ_W, Category.assoc, Iso.hom_inv_id_assoc, hδ_W]
  refine ⟨δ_ps * w_ps, ?_⟩
  rw [MonObj.comp_mul, hδ_ext, show j_PS ≫ w_ps = w_laur from rfl,
    show δ = γ * w_laur⁻¹ from rfl, _root_.mul_assoc, inv_mul_cancel, _root_.mul_one]

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
