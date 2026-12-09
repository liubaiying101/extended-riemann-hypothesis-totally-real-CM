module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.GlobL1Descent
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.GaloisQSeriesDescent
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.HaveI

/-!
# Global Intermediate Field `L_u1_glob(c)` and Unit Action (`GlobLU1Field`)

Constructs:
1. `yGlobAlgFQGlob M c` and `qExpGlobToEcyc_comp_qExp_Y_glob`.
2. `L_u1_glob M c := K_ext(c)^{Gal(E_cyc M / M.KGlob)}` inside `Frac(FormalQSeries F M_lev M.KGlob)`.
3. `L_u1_glob_unitAct M c : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ →* Aut_{K(M.Y c)}(L_u1_glob M c)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  New
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section GlobLU1Field

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- Shorthand for the global component `q`-lattice `rmLevelLiftQLattice` on `M.Y c`. -/
abbrev M_lev_glob (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  rmLevelLiftQLattice (P.t c) (M.he c) odd_one (M.hr c) (M.i c)

/-- `K(M.Y c)`-algebra structure on `Frac(FormalQSeries F (M_lev_glob M c) M.KGlob)` via `qExp_Y_glob`. -/
@[instance_reducible]
def yGlobAlgFQGlob
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    Algebra (M.Y c).functionField (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  (qExp_Y_glob M c).toAlgebra

lemma qExpGlobToEcyc_comp_qExp_Y_glob
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F)
    (y : letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
      (M.Y c).functionField) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
    letI : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
    qExpGlobToEcyc M c (qExp_Y_glob M c y) =
      qExp_U1 M c ((dominantFunctionFieldMap (u1ToUab M 𝔫 c)).hom (ψ_Y_to_Uab M c y)) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  let : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
  exact (RingHom.congr_fun (muTorsQExpData M c).qExp_U1_comp_u1ToUab (ψ_Y_to_Uab M c y)).symm

/-- `L_u1_glob(c) := K_ext(c)^{Gal(E_cyc M / M.KGlob)}` inside `Frac(FormalQSeries F M_lev M.KGlob)`. -/
def L_u1_glob
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
      yGlobAlgFQGlob M c
    IntermediateField (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  let : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
    kGlobAlgFQEcyc M c
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
    yGlobAlgFQGlob M c
  { carrier := {x | qExpGlobToEcyc M c x ∈ K_ext M c}
    mul_mem' := fun {x y} hx hy ↦ by
      change qExpGlobToEcyc M c (x * y) ∈ K_ext M c
      rw [(qExpGlobToEcyc M c).map_mul]; exact (K_ext M c).mul_mem hx hy
    one_mem' := by
      change qExpGlobToEcyc M c 1 ∈ K_ext M c
      rw [(qExpGlobToEcyc M c).map_one]; exact (K_ext M c).one_mem
    add_mem' := fun {x y} hx hy ↦ by
      change qExpGlobToEcyc M c (x + y) ∈ K_ext M c
      rw [(qExpGlobToEcyc M c).map_add]; exact (K_ext M c).add_mem hx hy
    zero_mem' := by
      change qExpGlobToEcyc M c 0 ∈ K_ext M c
      rw [(qExpGlobToEcyc M c).map_zero]; exact (K_ext M c).zero_mem
    algebraMap_mem' := fun y ↦ by
      change qExpGlobToEcyc M c (qExp_Y_glob M c y) ∈ K_ext M c
      rw [qExpGlobToEcyc_comp_qExp_Y_glob]
      exact (le_sup_left : K1_qExp M c ≤ K_ext M c) ⟨_, rfl⟩
    inv_mem' := fun {x} hx ↦ by
      have hinv : qExpGlobToEcyc M c x⁻¹ = (qExpGlobToEcyc M c x)⁻¹ := map_inv₀ _ x
      change qExpGlobToEcyc M c x⁻¹ ∈ K_ext M c
      rw [hinv]; exact (K_ext M c).inv_mem hx }

private lemma sigma_fixes_qExpGlobToEcyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F)
    (σ : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
      E_cyc M ≃ₐ[M.KGlob] E_cyc M)
    (x : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
      FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
    mapFracFormalQSeries (M_lev_glob M c) σ.toRingEquiv.toRingHom.injective (qExpGlobToEcyc M c x) =
      qExpGlobToEcyc M c x := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
  have h1 : (mapFracFormalQSeries (M_lev_glob M c) σ.toRingEquiv.toRingHom.injective).comp
      (qExpGlobToEcyc M c) = qExpGlobToEcyc M c :=
    IsFractionRing.ringHom_ext (A := FormalQSeries F (M_lev_glob M c) M.KGlob) fun s ↦ by
      simp only [RingHom.comp_apply]
      change mapFracFormalQSeries (M_lev_glob M c) σ.toRingEquiv.toRingHom.injective
          (mapFracFormalQSeries (M_lev_glob M c) (kGlobToEcyc M).injective (algebraMap _ _ s)) =
        mapFracFormalQSeries (M_lev_glob M c) (kGlobToEcyc M).injective (algebraMap _ _ s)
      rw [mapFracFormalQSeries_algebraMap, mapFracFormalQSeries_algebraMap]
      exact congrArg (algebraMap _ _) (FormalQSeries.ext (funext fun ν ↦ σ.commutes (s.coeff ν)))
  exact RingHom.congr_fun h1 x

lemma K_ext_unitAct_preserves_range_qExpGlobToEcyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ)
    {x : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
      FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)}
    (hx : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
      letI : Algebra M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
        kGlobAlgFQEcyc M c
      qExpGlobToEcyc M c x ∈ K_ext M c) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
      kGlobAlgFQEcyc M c
    (K_ext_unitAct M c a ⟨qExpGlobToEcyc M c x, hx⟩).1 ∈ Set.range (qExpGlobToEcyc M c) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (E_cyc M) := kGlobAlgebraEcyc M
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
    kGlobAlgFQEcyc M c
  refine galois_invariant_mem_qExpGlobToEcyc M c _ fun σ ↦ ?_
  have hgal : K_ext_galAct M c σ ⟨qExpGlobToEcyc M c x, hx⟩ = ⟨qExpGlobToEcyc M c x, hx⟩ :=
    Subtype.ext (sigma_fixes_qExpGlobToEcyc M c σ x)
  have hcomm := congrArg (fun φ ↦ (φ ⟨qExpGlobToEcyc M c x, hx⟩).1) (K_ext_unitAct_comm_galAct M c a σ)
  simp only [AlgEquiv.mul_apply] at hcomm
  change (K_ext_galAct M c σ (K_ext_unitAct M c a ⟨qExpGlobToEcyc M c x, hx⟩)).1 =
    (K_ext_unitAct M c a ⟨qExpGlobToEcyc M c x, hx⟩).1
  rw [hcomm, hgal]

/-- Pointwise function of `(𝓞 F / 𝔓)ˣ` on `L_u1_glob(c)`. -/
def L_u1_glob_unitFun
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ)
    (x : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
      letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) := yGlobAlgFQGlob M c
    ↥(L_u1_glob M c)) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) := yGlobAlgFQGlob M c
    ↥(L_u1_glob M c) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) := kGlobAlgFQEcyc M c
  let h := K_ext_unitAct_preserves_range_qExpGlobToEcyc M c a x.2
  ⟨h.choose, by change qExpGlobToEcyc M c h.choose ∈ K_ext M c; rw [h.choose_spec]; exact (K_ext_unitAct M c a ⟨_, x.2⟩).2⟩

lemma L_u1_glob_unitFun_qExpGlob
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ)
    (x : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
      letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
      letI : Algebra (M.Y c).functionField (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) := yGlobAlgFQGlob M c
      ↥(L_u1_glob M c)) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) := kGlobAlgFQEcyc M c
    qExpGlobToEcyc M c (L_u1_glob_unitFun M c a x).1 =
      (K_ext_unitAct M c a ⟨qExpGlobToEcyc M c x.1, x.2⟩).1 :=
  (K_ext_unitAct_preserves_range_qExpGlobToEcyc M c a x.2).choose_spec

lemma L_u1_glob_unitFun_comp
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a b : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ)
    (x : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
      letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
      letI : Algebra (M.Y c).functionField (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) := yGlobAlgFQGlob M c
      ↥(L_u1_glob M c)) :
    L_u1_glob_unitFun M c a (L_u1_glob_unitFun M c b x) = L_u1_glob_unitFun M c (a * b) x := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) := kGlobAlgFQEcyc M c
  let : Algebra (M.Y c).functionField (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) := yGlobAlgFQGlob M c
  refine Subtype.ext ((qExpGlobToEcyc M c).injective ?_)
  rw [L_u1_glob_unitFun_qExpGlob M c a _, L_u1_glob_unitFun_qExpGlob M c (a * b) x]
  have hsub : (⟨qExpGlobToEcyc M c (L_u1_glob_unitFun M c b x).1, (L_u1_glob_unitFun M c b x).2⟩ :
        ↥(K_ext M c)) = K_ext_unitAct M c b ⟨qExpGlobToEcyc M c x.1, x.2⟩ :=
    Subtype.ext (L_u1_glob_unitFun_qExpGlob M c b x)
  rw [hsub, map_mul]; rfl

lemma L_u1_glob_unitFun_one
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F)
    (x : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
      letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
      letI : Algebra (M.Y c).functionField (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) := yGlobAlgFQGlob M c
      ↥(L_u1_glob M c)) :
    L_u1_glob_unitFun M c 1 x = x := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
    kGlobAlgFQEcyc M c
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
    yGlobAlgFQGlob M c
  refine Subtype.ext ((qExpGlobToEcyc M c).injective ?_)
  rw [L_u1_glob_unitFun_qExpGlob M c 1 x, map_one]; rfl

lemma L_u1_glob_unitFun_commutes
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ)
    (y : letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
      (M.Y c).functionField) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
      yGlobAlgFQGlob M c
    L_u1_glob_unitFun M c a (algebraMap (M.Y c).functionField ↥(L_u1_glob M c) y) =
      algebraMap (M.Y c).functionField ↥(L_u1_glob M c) y := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_Uab_glob M c
  let : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
    kGlobAlgFQEcyc M c
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
    yGlobAlgFQGlob M c
  refine Subtype.ext ((qExpGlobToEcyc M c).injective ?_)
  rw [L_u1_glob_unitFun_qExpGlob M c a _]
  change (K_ext_unitAct M c a ⟨qExpGlobToEcyc M c (qExp_Y_glob M c y), _⟩).1 =
    qExpGlobToEcyc M c (qExp_Y_glob M c y)
  have hsub : (⟨qExpGlobToEcyc M c (qExp_Y_glob M c y),
        (L_u1_glob M c).algebraMap_mem y⟩ : ↥(K_ext M c)) =
      ⟨qExp_U1 M c ((dominantFunctionFieldMap (u1ToUab M 𝔫 c)).hom (ψ_Y_to_Uab M c y)),
        (le_sup_left : K1_qExp M c ≤ K_ext M c) ⟨_, rfl⟩⟩ :=
    Subtype.ext (qExpGlobToEcyc_comp_qExp_Y_glob M c y)
  have := isIso_muTorsActScheme_left M c a
  rw [hsub, K_ext_unitAct_apply_qExp]
  have hc := ConcreteCategory.congr_hom (dominantFunctionFieldMap_comp
    (muTorsActScheme M c a).left (u1ToUab M 𝔫 c)) (ψ_Y_to_Uab M c y)
  rw [ConcreteCategory.comp_apply] at hc
  have huab : (muTorsActScheme M c a).left ≫ u1ToUab M 𝔫 c = u1ToUab M 𝔫 c := by
    change (act_U1 M c a).asIso.hom.left ≫ u1ToUab M 𝔫 c = u1ToUab M 𝔫 c
    exact act_U1_comp_u1ToUab M c a
  rw [← hc, dominantFunctionFieldMap_eq_of_eq huab, qExpGlobToEcyc_comp_qExp_Y_glob]

/-- Commuting `(𝓞 F / 𝔓)ˣ`-action on `L_u1_glob(c)` over `K(M.Y c)`. -/
def L_u1_glob_unitAct
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : Algebra (M.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
      yGlobAlgFQGlob M c
    (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ →*
      (↥(L_u1_glob M c) ≃ₐ[(M.Y c).functionField] ↥(L_u1_glob M c)) :=
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  let : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
  let : Algebra M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
    kGlobAlgFQEcyc M c
  let : Algebra (M.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
    yGlobAlgFQGlob M c
  { toFun := fun a ↦
      { toFun := L_u1_glob_unitFun M c a
        invFun := L_u1_glob_unitFun M c a⁻¹
        left_inv := fun x ↦ by rw [L_u1_glob_unitFun_comp, inv_mul_cancel, L_u1_glob_unitFun_one]
        right_inv := fun x ↦ by rw [L_u1_glob_unitFun_comp, mul_inv_cancel, L_u1_glob_unitFun_one]
        map_mul' := fun x y ↦ Subtype.ext <| (qExpGlobToEcyc M c).injective <| by
          have hm : qExpGlobToEcyc M c (L_u1_glob_unitFun M c a x * L_u1_glob_unitFun M c a y).1 =
              qExpGlobToEcyc M c (L_u1_glob_unitFun M c a x).1 *
                qExpGlobToEcyc M c (L_u1_glob_unitFun M c a y).1 :=
            (qExpGlobToEcyc M c).map_mul _ _
          have hsub : (⟨qExpGlobToEcyc M c (x * y).1, (x * y).2⟩ : ↥(K_ext M c)) =
              ⟨qExpGlobToEcyc M c x.1, x.2⟩ * ⟨qExpGlobToEcyc M c y.1, y.2⟩ :=
            Subtype.ext ((qExpGlobToEcyc M c).map_mul x.1 y.1)
          rw [L_u1_glob_unitFun_qExpGlob M c a (x * y), hsub, hm,
            L_u1_glob_unitFun_qExpGlob M c a x, L_u1_glob_unitFun_qExpGlob M c a y]
          exact congrArg Subtype.val ((K_ext_unitAct M c a).map_mul
            ⟨qExpGlobToEcyc M c x.1, x.2⟩ ⟨qExpGlobToEcyc M c y.1, y.2⟩)
        map_add' := fun x y ↦ Subtype.ext <| (qExpGlobToEcyc M c).injective <| by
          have ha : qExpGlobToEcyc M c (L_u1_glob_unitFun M c a x + L_u1_glob_unitFun M c a y).1 =
              qExpGlobToEcyc M c (L_u1_glob_unitFun M c a x).1 +
                qExpGlobToEcyc M c (L_u1_glob_unitFun M c a y).1 :=
            (qExpGlobToEcyc M c).map_add _ _
          have hsub : (⟨qExpGlobToEcyc M c (x + y).1, (x + y).2⟩ : ↥(K_ext M c)) =
              ⟨qExpGlobToEcyc M c x.1, x.2⟩ + ⟨qExpGlobToEcyc M c y.1, y.2⟩ :=
            Subtype.ext ((qExpGlobToEcyc M c).map_add x.1 y.1)
          rw [L_u1_glob_unitFun_qExpGlob M c a (x + y), hsub, ha,
            L_u1_glob_unitFun_qExpGlob M c a x, L_u1_glob_unitFun_qExpGlob M c a y]
          exact congrArg Subtype.val ((K_ext_unitAct M c a).map_add
            ⟨qExpGlobToEcyc M c x.1, x.2⟩ ⟨qExpGlobToEcyc M c y.1, y.2⟩)
        commutes' := L_u1_glob_unitFun_commutes M c a }
    map_one' := AlgEquiv.ext fun x ↦ L_u1_glob_unitFun_one M c x
    map_mul' := fun a b ↦ AlgEquiv.ext fun x ↦ (L_u1_glob_unitFun_comp M c a b x).symm }

lemma L_u1_glob_unitAct_qExpGlob
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ)
    (x : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
      letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
      letI : Algebra (M.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev_glob M c) M.KGlob)) :=
        yGlobAlgFQGlob M c
      ↥(L_u1_glob M c)) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) M.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev_glob M c) (E_cyc M)) := isDomain_formalQSeries
    letI : Algebra M.KGlob (FractionRing (FormalQSeries F (M_lev_glob M c) (E_cyc M))) :=
      kGlobAlgFQEcyc M c
    qExpGlobToEcyc M c (L_u1_glob_unitAct M c a x).1 =
      (K_ext_unitAct M c a ⟨qExpGlobToEcyc M c x.1, x.2⟩).1 :=
  L_u1_glob_unitFun_qExpGlob M c a x

end GlobLU1Field

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
