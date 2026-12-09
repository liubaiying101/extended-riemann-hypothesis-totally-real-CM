module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatSpecialFiber
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Completed Cusp Stalks `Ô_{Y_{O_unr}, c} ≃+* FormalRingQ0Lat O_unr` & `C0_aug` Base Change

1. Lifts `rmAugNullChartToFormalRingQ0` on the standard affine chart
   `V₀ := (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)` from `O_glob` (`CycAway (M * m) (M_T * M * m)`)
   to `S.OUnr` and to the base-changed affine chart `(V₀)_{O_unr}` (`rmAugNullBaseChangeChartHom`).
2. Packages `CuspChartData pkg c` at any point `c : pkg.Y_unr` and proves
   `cuspStalkEquivFormalRingQ0Lat`:
   `AdicCompletion (maximalIdeal (pkg.Y_unr.presheaf.stalk c)) (pkg.Y_unr.presheaf.stalk c) ≃+*`
   `FormalRingQ0Lat ... S.OUnr`.
3. Descends to the special fiber via `FormalRingQ0LatSpecialFiber`, yielding
   `specialFiberCuspStalkEquivFormalRingQ0Lat`:
   `Ô_{Y_k, x_k} ≃+* FormalRingQ0Lat ... (ResidueField S.OUnr)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.RMModuli New New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange

section AugC0BaseChangeChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
  {hpad : RMHasPadding F r 1} {i : ℕ}
  {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {M m : ℕ} [NeZero M] [NeZero m]

/-- `mkGlobalAugmentedSetup` contains a `|T|`-th root of unity `ζ_T` mapping to
`zetaLevelComplex` whenever `|T| ∣ M`. -/
theorem exists_zetaLevelComplex_of_mkGlobalAugmentedSetup
    (hMT_dvd : Nat.card (RMLevelIndex P e (r * r * n)) ∣ M) :
    let G := mkGlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m
    ∃ ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ,
      G.ιO ζ_T = zetaLevelComplex P e n r :=
  exists_zetaLevelComplex_in_oGlob P e n r M m hMT_dvd

/-- Base-changed `C0_aug` chart homomorphism `Γ(C0_aug, V₀) →+* FormalRingQ0 ... S.OUnr`
via `S.toUnr : O_glob →+* S.OUnr`. -/
def rmAugNullChartToFormalRingQ0_oUnr
    (G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m)
    {p : ℕ} [Fact p.Prime] {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)}
    [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    (S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD)
    (ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
    (hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r) :
    Γ(G.C0_aug.scheme.left, (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)) →+*
      FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
        (rmAugCuspUnitSubgroup_le_totPos P e n r) S.OUnr :=
  let φ_glob := rmAugNullChartToFormalRingQ0 G.hιO ζ_T hζ_T G.C0_aug
  (formalRingQ0Map (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
    (rmAugCuspUnitSubgroup_le_totPos P e n r) S.toUnr).comp φ_glob

def formalRingQ0ConstHom (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (R : Type*) [CommRing R] : R →+* FormalRingQ0 M_hi U hU R where
  toFun := formalRingQ0Const M_hi U hU
  map_one' := Subtype.ext (map_one FormalQSeries.constHom)
  map_zero' := Subtype.ext (map_zero FormalQSeries.constHom)
  map_add' _ _ := Subtype.ext (map_add FormalQSeries.constHom _ _)
  map_mul' _ _ := Subtype.ext (map_mul FormalQSeries.constHom _ _)

/-- Base-changed `C0_aug` chart homomorphism on the pullback affine open `p_C0 ⁻¹ᵁ V₀` of
`C0_aug ×_{Spec O_glob} Spec S.OUnr` into `FormalRingQ0 ... S.OUnr`. -/
def rmAugNullBaseChangeChartHom
    (G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m)
    {p : ℕ} [Fact p.Prime] {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)}
    [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    (S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD)
    (ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
    (hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r) :
    let C0_unr := pullback G.C0_aug.scheme.hom (Spec.map (CommRingCat.ofHom S.toUnr))
    let p_C0 := pullback.fst G.C0_aug.scheme.hom (Spec.map (CommRingCat.ofHom S.toUnr))
    let V₀ := (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)
    Γ(C0_unr, p_C0 ⁻¹ᵁ V₀) →+*
      FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
        (rmAugCuspUnitSubgroup_le_totPos P e n r) S.OUnr := by
  intro C0_unr p_C0 V₀
  letI : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let hV₀ : IsAffineOpen V₀ :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle G.C0_aug).exists_affine_chart (Sum.inl 0))
  let hch := Classical.choose_spec
    ((isProjEmbedding_rmAugC0Bundle G.C0_aug).exists_affine_chart (Sum.inl 0))
  let π₀ := Classical.choose hch
  have hπ₀ := Classical.choose_spec hch
  let A := Γ(G.C0_aug.scheme.left, V₀)
  let V₀_unr := p_C0 ⁻¹ᵁ V₀
  have : IsAffineHom (Spec.map (CommRingCat.ofHom S.toUnr)) := inferInstance
  have : IsAffineHom p_C0 :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  have hV₀_unr : IsAffineOpen V₀_unr := hV₀.preimage p_C0
  let b₀ : CommRingCat.of (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) ⟶ A :=
    (Scheme.Spec.preimage (hV₀.fromSpec ≫ G.C0_aug.scheme.hom)).unop
  have hb₀ : Spec.map b₀ = hV₀.fromSpec ≫ G.C0_aug.scheme.hom :=
    Scheme.Spec.map_preimage _
  let _ : IsOpenImmersion hV₀.fromSpec := by
    rw [← hV₀.isoSpec_inv_ι]
    infer_instance
  let toSpecA : V₀_unr.toScheme ⟶ Spec A :=
    IsOpenImmersion.lift hV₀.fromSpec (V₀_unr.ι ≫ p_C0) (fun _ ⟨y, hy⟩ ↦ by
      rw [← hV₀.isoSpec_inv_ι]
      refine hy ▸ ⟨hV₀.isoSpec.hom ⟨p_C0 y.1, y.2⟩, ?_⟩
      change (hV₀.isoSpec.hom ≫ hV₀.isoSpec.inv ≫ V₀.ι) ⟨p_C0 y.1, y.2⟩ = _
      rw [← Category.assoc, hV₀.isoSpec.hom_inv_id, Category.id_comp]
      rfl)
  have htoSpecA : toSpecA ≫ hV₀.fromSpec = V₀_unr.ι ≫ p_C0 :=
    IsOpenImmersion.lift_fac _ _ _
  let q_unr : V₀_unr.toScheme ⟶ Spec (.of S.OUnr) :=
    V₀_unr.ι ≫ pullback.snd G.C0_aug.scheme.hom (Spec.map (CommRingCat.ofHom S.toUnr))
  let liftCone (c : PullbackCone (Spec.map b₀) (Spec.map (CommRingCat.ofHom S.toUnr))) :
      c.pt ⟶ V₀_unr.toScheme :=
    let hcond : (c.fst ≫ hV₀.fromSpec) ≫ G.C0_aug.scheme.hom =
        c.snd ≫ Spec.map (CommRingCat.ofHom S.toUnr) := by
      rw [Category.assoc, ← hb₀]; exact c.condition
    IsOpenImmersion.lift V₀_unr.ι (pullback.lift (c.fst ≫ hV₀.fromSpec) c.snd hcond)
      (fun _ ⟨x, hx⟩ ↦ hx ▸ ⟨⟨_, by
        change (pullback.lift (c.fst ≫ hV₀.fromSpec) c.snd hcond ≫ p_C0) x ∈ V₀
        rw [pullback.lift_fst, Scheme.Hom.comp_apply, ← hV₀.isoSpec_inv_ι,
          Scheme.Hom.comp_apply]
        exact (hV₀.isoSpec.inv (c.fst x)).2⟩, rfl⟩)
  have hliftCone (c : PullbackCone (Spec.map b₀) (Spec.map (CommRingCat.ofHom S.toUnr))) :
      liftCone c ≫ V₀_unr.ι =
        pullback.lift (c.fst ≫ hV₀.fromSpec) c.snd
          (by rw [Category.assoc, ← hb₀]; exact c.condition) :=
    IsOpenImmersion.lift_fac _ _ _
  have hpb_SpecA : IsPullback toSpecA q_unr (Spec.map b₀) (Spec.map (CommRingCat.ofHom S.toUnr)) := by
    refine ⟨⟨by
      dsimp only [q_unr]
      rw [hb₀, ← Category.assoc, htoSpecA, Category.assoc, pullback.condition,
        Category.assoc]⟩,
      ⟨PullbackCone.IsLimit.mk _ liftCone
        (fun c ↦ by
          rw [← cancel_mono hV₀.fromSpec, Category.assoc, htoSpecA, ← Category.assoc,
            hliftCone c, pullback.lift_fst])
        (fun c ↦ by
          dsimp only [q_unr]
          rw [← Category.assoc, hliftCone c, pullback.lift_snd])
        (fun c m hm1 hm2 ↦ by
          rw [← cancel_mono V₀_unr.ι, hliftCone c]
          apply pullback.hom_ext
          · rw [Category.assoc, ← htoSpecA, ← Category.assoc, hm1, pullback.lift_fst]
          · simpa [q_unr, Category.assoc] using hm2)⟩⟩
  let Q_unr := FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
    (rmAugCuspUnitSubgroup_le_totPos P e n r) S.OUnr
  let φ_unr : A ⟶ CommRingCat.of Q_unr :=
    CommRingCat.ofHom (rmAugNullChartToFormalRingQ0_oUnr G S ζ_T hζ_T)
  let c_unr : CommRingCat.of S.OUnr ⟶ CommRingCat.of Q_unr :=
    CommRingCat.ofHom (formalRingQ0ConstHom _ _ _ S.OUnr)
  have hb₀_eq : π₀.comp MvPolynomial.C = b₀.hom := by
    have hs : Spec.map (CommRingCat.ofHom (π₀.comp MvPolynomial.C)) = Spec.map b₀ :=
      hπ₀.2.1.trans hb₀.symm
    exact congrArg (fun x ↦ CommRingCat.Hom.hom x.unop) (Scheme.Spec.map_injective hs)
  have hcompat : b₀ ≫ φ_unr = CommRingCat.ofHom S.toUnr ≫ c_unr := by
    refine CommRingCat.hom_ext (RingHom.ext fun o ↦ ?_)
    change φ_unr.hom (b₀.hom o) = c_unr.hom (S.toUnr o)
    rw [← hb₀_eq, RingHom.comp_apply]
    refine Subtype.ext (FormalQSeries.ext (funext fun ν ↦ ?_))
    change S.toUnr ((rmAugNullChartToFormalRingQ0 G.hιO ζ_T hζ_T G.C0_aug
      (π₀ (MvPolynomial.C o))).1.coeff ν) =
      (FormalQSeries.constHom (S.toUnr o)).coeff ν
    have heval : (rmAugNullChartToFormalRingQ0 G.hιO ζ_T hζ_T G.C0_aug
        (π₀ (MvPolynomial.C o))).1 = FormalQSeries.constHom o := by
      change affineChartQSeriesHom π₀ hπ₀.1 _ _ (π₀ (MvPolynomial.C o)) = _
      rw [affineChartQSeriesHom_apply, MvPolynomial.eval₂_C]
    rw [heval]
    classical
    change S.toUnr (if ν = PosSupport.zero _ then o else 0) =
      if ν = PosSupport.zero _ then S.toUnr o else 0
    split_ifs <;> simp
  have hspec_compat : Spec.map φ_unr ≫ Spec.map b₀ =
      Spec.map c_unr ≫ Spec.map (CommRingCat.ofHom S.toUnr) := by
    rw [← Spec.map_comp, ← Spec.map_comp, hcompat]
  let g_spec : Spec (.of Q_unr) ⟶ Spec Γ(C0_unr, V₀_unr) :=
    hpb_SpecA.lift (Spec.map φ_unr) (Spec.map c_unr) hspec_compat ≫ hV₀_unr.isoSpec.hom
  exact (Scheme.Spec.preimage g_spec).unop.hom

end AugC0BaseChangeChart

section BoundaryCuspStalks

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
  {hpad : RMHasPadding F r 1} {i : ℕ}
  {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
  {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
  {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)}
  [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
  {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}

/-- Local cusp-chart data into `FormalRingQ0Lat ... S.OUnr` at a point `c : pkg.Y_unr` of the
base-changed minimal compactification `Y_{O_unr}`. -/
structure CuspChartData (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (c : pkg.Y_unr) : Type 1 where
  L : Submodule ℤ F
  M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ
  hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
  U_sub : Subgroup (𝓞 F)ˣ
  hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)
  hUL : ∀ u ∈ U_sub, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L
  ψ : pkg.Y_unr.presheaf.stalk c →+* FormalRingQ0Lat L M_hi hL_hi U_sub hU hUL S.OUnr
  [instLocal : IsLocalHom ψ]
  hinj : Function.Injective (formalRingQ0LatAdicLiftHom ψ)
  hint : (formalRingQ0LatAdicLiftHom ψ).IsIntegral
  hfrac : ∀ s : FormalRingQ0Lat L M_hi hL_hi U_sub hU hUL S.OUnr,
    ∃ a b : AdicCompletion (maximalIdeal (pkg.Y_unr.presheaf.stalk c))
        (pkg.Y_unr.presheaf.stalk c),
      b ≠ 0 ∧ formalRingQ0LatAdicLiftHom ψ b * s = formalRingQ0LatAdicLiftHom ψ a
  hϖ_compat : ∀ ϖ : S.OUnr,
    ψ (pkg.Y_unr.presheaf.germ ⊤ c trivial
        (pkg.toBase_unr.appTop ((Scheme.ΓSpecIso (.of S.OUnr)).inv ϖ))) =
      FormalRingQ0Lat.constHom S.OUnr ϖ

attribute [instance] CuspChartData.instLocal

/-- Completed cusp-stalk isomorphism
`Ô_{Y_{O_unr}, c} ≃+* FormalRingQ0Lat ... S.OUnr` at any cusp `c : pkg.Y_unr` equipped with
`CuspChartData pkg c`. -/
def cuspStalkEquivFormalRingQ0Lat
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (c : pkg.Y_unr) (hc : CuspChartData pkg c) :
    AdicCompletion (maximalIdeal (pkg.Y_unr.presheaf.stalk c)) (pkg.Y_unr.presheaf.stalk c) ≃+*
      FormalRingQ0Lat hc.L hc.M_hi hc.hL_hi hc.U_sub hc.hU hc.hUL S.OUnr :=
  have : IsDomain (pkg.Y_unr.presheaf.stalk c) :=
    (isNormalScheme_iff_forall_stalk.mp pkg.h_normal c).1
  have : IsIntegrallyClosed (pkg.Y_unr.presheaf.stalk c) :=
    (isNormalScheme_iff_forall_stalk.mp pkg.h_normal c).2
  have : IsGRing (pkg.Y_unr.presheaf.stalk c) := pkg.h_gring c
  have : IsAdicComplete (maximalIdeal S.OUnr) S.OUnr := S.isAdicComplete_oUnr
  cuspChartIsoLat_of_isGRing hc.ψ hc.hinj hc.hint hc.hfrac

theorem cuspStalkEquivFormalRingQ0Lat_uniformizer
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (c : pkg.Y_unr) (hc : CuspChartData pkg c) (ϖ : S.OUnr) :
    cuspStalkEquivFormalRingQ0Lat pkg c hc
        (AdicCompletion.of (maximalIdeal (pkg.Y_unr.presheaf.stalk c))
          (pkg.Y_unr.presheaf.stalk c)
          (pkg.Y_unr.presheaf.germ ⊤ c trivial
            (pkg.toBase_unr.appTop ((Scheme.ΓSpecIso (.of S.OUnr)).inv ϖ)))) =
      FormalRingQ0Lat.constHom S.OUnr ϖ := by
  have : IsDomain (pkg.Y_unr.presheaf.stalk c) :=
    (isNormalScheme_iff_forall_stalk.mp pkg.h_normal c).1
  have : IsIntegrallyClosed (pkg.Y_unr.presheaf.stalk c) :=
    (isNormalScheme_iff_forall_stalk.mp pkg.h_normal c).2
  have : IsGRing (pkg.Y_unr.presheaf.stalk c) := pkg.h_gring c
  have : IsAdicComplete (maximalIdeal S.OUnr) S.OUnr := S.isAdicComplete_oUnr
  change formalRingQ0LatAdicLiftHom hc.ψ _ = _
  rw [formalRingQ0LatAdicLiftHom_of]
  exact hc.hϖ_compat ϖ

/-- Special-fiber completed cusp-stalk isomorphism
`Ô_{Y_k, x_k} ≃+* FormalRingQ0Lat ... (ResidueField S.OUnr)` at any special-fiber point `x_k`
whose image in `Y_{O_unr}` carries `CuspChartData`. -/
theorem specialFiberCuspStalkEquivFormalRingQ0Lat
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (x_k : (specialFiber S.OUnr pkg.toBase_unr).left)
    (hc : CuspChartData pkg (specialFiberι S.OUnr pkg.toBase_unr x_k)) :
    Nonempty (AdicCompletion
        (maximalIdeal ((specialFiber S.OUnr pkg.toBase_unr).left.presheaf.stalk x_k))
        ((specialFiber S.OUnr pkg.toBase_unr).left.presheaf.stalk x_k) ≃+*
      FormalRingQ0Lat hc.L hc.M_hi hc.hL_hi hc.U_sub hc.hU hc.hUL (ResidueField S.OUnr)) := by
  have : IsProper pkg.toBase_unr := pkg.h_proper
  have : IsLocallyNoetherian pkg.Y_unr :=
    LocallyOfFiniteType.isLocallyNoetherian pkg.toBase_unr
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S.OUnr
  have hker : RingHom.ker (IsLocalRing.residue S.OUnr) = Ideal.span {ϖ} :=
    IsLocalRing.ker_residue.trans hϖ.maximalIdeal_eq
  exact nonempty_ringEquiv_adicCompletion_specialFiber_stalk_of_ringEquiv_formalRingQ0Lat
    ϖ hϖ (IsLocalRing.residue S.OUnr) IsLocalRing.residue_surjective hker pkg.toBase_unr x_k
    (cuspStalkEquivFormalRingQ0Lat pkg (specialFiberι S.OUnr pkg.toBase_unr x_k) hc)
    (cuspStalkEquivFormalRingQ0Lat_uniformizer pkg (specialFiberι S.OUnr pkg.toBase_unr x_k)
      hc ϖ)

end BoundaryCuspStalks

end Lib.HilbertModularForms.Geometry.Engine.BaseChange
