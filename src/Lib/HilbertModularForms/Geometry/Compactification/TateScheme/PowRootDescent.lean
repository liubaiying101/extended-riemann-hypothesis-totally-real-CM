module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.PowDescent
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Mathlib.Tactic.TypeStar

/-!
# Integral-closure root extraction for sections of invertible sheaves

On a normal integral scheme `X`, suppose `L` is an invertible sheaf equipped with a trivialisation
`e : L^{⊗N} ≅ 𝒪_X` (`N > 0`), and `t ∈ Γ(L, ⊤)` is a global section whose `N`-th tensor power
satisfies `e(t^{⊗N}) = u · h^N` for a nonzero global regular function `h ∈ Γ(X, ⊤)` and a global
unit `u ∈ Γ(X, ⊤)ˣ`. Then `t` factors uniquely as `t = h • σ` for a nowhere-vanishing global
section `σ ∈ Γ(L, ⊤)` (hence trivialising `L`).

## Main results

- `exists_isUnit_eq_mul_of_pow_mul_eq`: pure algebra step in an integrally closed domain `R`.
- `smul_res_injective_of_ne_zero` and `eq_of_smul_eq_of_ne_zero`: on a normal integral scheme,
  multiplication by a nonzero global regular function `h` is injective on sections of any
  invertible sheaf over any open.
- `exists_generator_of_tensorPow_eq_mul_pow` and `existsUnique_generator_of_tensorPow_eq_mul_pow`:
  existence and uniqueness of the nowhere-vanishing global generator `σ` with `h • σ = t`.
- `InvertibleSheaf.isoTrivialOfTensorPowEqMulPow`: resulting trivialisation
  `L ≅ InvertibleSheaf.trivial X`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

universe u

/-- **Pure algebra root extraction.** In an integrally closed domain `R`, if `c ^ N * v = u * h ^ N`
with `N > 0`, `v` and `u` units, and `h ≠ 0`, then `c = h * w` for a unit `w ∈ R`. -/
theorem exists_isUnit_eq_mul_of_pow_mul_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] {N : ℕ} (hN : 0 < N) {c v u h : R}
    (hv : IsUnit v) (hu : IsUnit u) (hh : h ≠ 0) (heq : c ^ N * v = u * h ^ N) :
    ∃ w : R, IsUnit w ∧ c = h * w := by
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι : Function.Injective ι := IsFractionRing.injective R K
  have hc : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_pow hN.ne', zero_mul] at heq
    rcases mul_eq_zero.mp heq.symm with hu0 | hh0
    · exact hu.ne_zero hu0
    · exact pow_ne_zero N hh hh0
  have hιh : ι h ≠ 0 := (map_ne_zero_iff ι hι).mpr hh
  have hιc : ι c ≠ 0 := (map_ne_zero_iff ι hι).mpr hc
  obtain ⟨v', hv'⟩ := hv.exists_right_inv
  obtain ⟨u', hu'⟩ := hu.exists_right_inv
  have hxpow : (ι c / ι h) ^ N = ι (u * v') := by
    rw [div_pow, div_eq_iff (pow_ne_zero N hιh)]
    calc
      ι c ^ N = ι (c ^ N * v * v') := by rw [mul_assoc, hv', mul_one, map_pow]
      _ = ι (u * h ^ N * v') := by rw [heq]
      _ = ι (u * v') * ι h ^ N := by rw [mul_right_comm, map_mul, map_pow]
  obtain ⟨w, hw⟩ :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hN (hxpow ▸ isIntegral_algebraMap)
  have hcw : c = h * w := hι <| by
    rw [map_mul, hw, mul_div_cancel₀ _ hιh]
  have hypow : (ι h / ι c) ^ N = ι (v * u') := by
    rw [div_pow, div_eq_iff (pow_ne_zero N hιc)]
    calc
      ι h ^ N = ι (u * h ^ N * u') := by rw [mul_right_comm, hu', one_mul, map_pow]
      _ = ι (c ^ N * v * u') := by rw [← heq]
      _ = ι (v * u') * ι c ^ N := by rw [mul_assoc, mul_comm (c ^ N), map_mul, map_pow]
  obtain ⟨w', hw'⟩ :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hN (hypow ▸ isIntegral_algebraMap)
  have hww' : w * w' = 1 := hι <| by
    rw [map_mul, map_one, hw, hw', div_mul_div_cancel₀ hιh, div_self hιc]
  exact ⟨w, .of_mul_eq_one w' hww', hcw⟩

/-- On a normal integral scheme `X`, multiplication by the restriction of a nonzero global regular
function `h : Γ(X, ⊤)` is injective on sections of any invertible sheaf `L` over any open `W`. -/
theorem smul_res_injective_of_ne_zero {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
    (L : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    {h : Γ(X, ⊤)} (hh : h ≠ 0) (W : X.Opens) :
    Function.Injective fun m : Γ(L, W) ↦ X.presheaf.map W.leTop.op h • m := by
  intro m₁ m₂ hm
  refine TopCat.Presheaf.section_ext (⟨L.presheaf, L.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    W m₁ m₂ fun x hx ↦ ?_
  have hgerm : X.presheaf.germ ⊤ x trivial h • L.presheaf.germ W x hx m₁ =
      X.presheaf.germ ⊤ x trivial h • L.presheaf.germ W x hx m₂ := by
    have h1 := congrArg (L.presheaf.germ W x hx) hm
    rw [Scheme.Modules.germ_smul, Scheme.Modules.germ_smul,
      TopCat.Presheaf.germ_res_apply] at h1
    exact h1
  have hne : X.presheaf.germ ⊤ x trivial h ≠ 0 := fun h0 ↦
    hh (germ_injective_of_isIntegral X x trivial
      (h0.trans (map_zero (X.presheaf.germ ⊤ x trivial).hom).symm))
  obtain ⟨e⟩ := Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible L x
  apply e.symm.injective
  have heq : X.presheaf.germ ⊤ x trivial h * e.symm (L.presheaf.germ W x hx m₁) =
      X.presheaf.germ ⊤ x trivial h * e.symm (L.presheaf.germ W x hx m₂) := by
    simpa only [LinearEquiv.map_smul, smul_eq_mul] using congrArg e.symm hgerm
  exact mul_left_cancel₀ hne heq

/-- Uniqueness of division by a nonzero global regular function `h` on global sections of an
invertible sheaf on a normal integral scheme. -/
theorem eq_of_smul_eq_of_ne_zero {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
    (L : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    {h : Γ(X, ⊤)} (hh : h ≠ 0) {σ₁ σ₂ : Γ(L, ⊤)} (hσ : h • σ₁ = h • σ₂) :
    σ₁ = σ₂ := by
  refine smul_res_injective_of_ne_zero L hh ⊤ ?_
  have hid : (⊤ : X.Opens).leTop = 𝟙 ⊤ := rfl
  simpa only [hid, op_id, X.presheaf.map_id, ConcreteCategory.id_apply] using hσ

/-- **Integral-closure root extraction.** On a normal integral scheme `X`, if `L` is an invertible
sheaf with `e : L^{⊗N} ≅ 𝒪_X` (`N > 0`) sending `t^{⊗N}` to `u * h ^ N` (`h ≠ 0`, `u` a global
unit), then there is a nowhere-vanishing global section `σ ∈ Γ(L, ⊤)` such that `h • σ = t`. -/
theorem exists_generator_of_tensorPow_eq_mul_pow {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
    (L : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L] {N : ℕ} (hN : 0 < N)
    (e : TauCeti.tensorPow L N ≅ (𝟙_ X.Modules : X.Modules)) (t : Γ(L, ⊤)) (h : Γ(X, ⊤))
    (hh : h ≠ 0) (u : Γ(X, ⊤)ˣ)
    (he : (show Γ(X, ⊤) from
      Scheme.Modules.Hom.app e.hom ⊤ (Scheme.Modules.tensorPowSection t N)) = u * h ^ N) :
    ∃ σ : Γ(L, ⊤), L.nonvanishingLocus σ = ⊤ ∧ h • σ = t := by
  have hresX {U V : X.Opens} (j : U ⟶ V) (f : Γ(X, ⊤)) :
      X.presheaf.map j.op (X.presheaf.map V.leTop.op f) = X.presheaf.map U.leTop.op f := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have hresL {U V : X.Opens} (j : U ⟶ V) (m : Γ(L, ⊤)) :
      L.presheaf.map j.op (L.presheaf.map V.leTop.op m) = L.presheaf.map U.leTop.op m := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  -- Step 1: Locally around every `x : X`, construct `W ∋ x` and a nowhere-vanishing `σW` with
  -- `h|_W • σW = t|_W`.
  have hloc (x : X) : ∃ (W : X.Opens) (_ : x ∈ W) (σW : Γ(L, W)),
      X.presheaf.map W.leTop.op h • σW = L.presheaf.map W.leTop.op t ∧
      W ≤ L.nonvanishingLocus σW := by
    obtain ⟨V, tr, hxV⟩ := Scheme.Modules.exists_mem_trivialization L x
    let b : Γ(L, V) := Scheme.Modules.trivializationGenerator L tr
    have hb : L.nonvanishingLocus b = V :=
      Scheme.Modules.nonvanishingLocus_trivializationGenerator tr
    obtain ⟨c, hc⟩ :=
      Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hb.ge (L.presheaf.map V.leTop.op t)
    beta_reduce at hc
    let v : Γ(X, V) :=
      show Γ(X, V) from Scheme.Modules.Hom.app e.hom V (Scheme.Modules.tensorPowSection b N)
    have hv_locus : X.basicOpen v = V := by
      have h1 : (𝟙_ X.Modules : X.Modules).nonvanishingLocus
          (e.hom.app V (Scheme.Modules.tensorPowSection b N)) = V := by
        rw [Scheme.Modules.nonvanishingLocus_hom_app e,
          Scheme.Modules.nonvanishingLocus_tensorPowSection b hN, hb]
      exact (Scheme.Modules.nonvanishingLocus_unit (X := X) (U := V) v).symm.trans h1
    have hrelV :
        c ^ N * v = X.presheaf.map V.leTop.op (u : Γ(X, ⊤)) * X.presheaf.map V.leTop.op h ^ N := by
      have hnat := e.hom.mapPresheaf.naturality_apply V.leTop.op
        (Scheme.Modules.tensorPowSection t N)
      simp only [Scheme.Modules.mapPresheaf_app, unop_op] at hnat
      have hlhs : e.hom.app V ((TauCeti.tensorPow L N).presheaf.map V.leTop.op
          (Scheme.Modules.tensorPowSection t N)) = c ^ N • v := by
        rw [Scheme.Modules.map_tensorPowSection, ← hc, Scheme.Modules.tensorPowSection_smul,
          Scheme.Modules.Hom.app_smul]
        rfl
      have hrhs : (𝟙_ X.Modules : X.Modules).presheaf.map V.leTop.op
          (e.hom.app ⊤ (Scheme.Modules.tensorPowSection t N)) =
          X.presheaf.map V.leTop.op (u : Γ(X, ⊤)) * X.presheaf.map V.leTop.op h ^ N := by
        change X.presheaf.map V.leTop.op
          (show Γ(X, ⊤) from e.hom.app ⊤ (Scheme.Modules.tensorPowSection t N)) = _
        rw [he, map_mul, map_pow]
      exact (show c ^ N * v = c ^ N • v from rfl).trans (hlhs.symm.trans (hnat.trans hrhs))
    -- Take germs at `x` and extract the root unit `wg` in the integrally closed stalk `𝒪_{X,x}`.
    have hvg : IsUnit (X.presheaf.germ V x hxV v) :=
      (X.mem_basicOpen v x hxV).mp (hv_locus.symm ▸ hxV)
    have hug : IsUnit (X.presheaf.germ ⊤ x trivial (u : Γ(X, ⊤))) :=
      u.isUnit.map (X.presheaf.germ ⊤ x trivial).hom
    have hhg : X.presheaf.germ ⊤ x trivial h ≠ 0 := fun h0 ↦
      hh (germ_injective_of_isIntegral X x trivial
        (h0.trans (map_zero (X.presheaf.germ ⊤ x trivial).hom).symm))
    have hrel_germ :
        X.presheaf.germ V x hxV c ^ N * X.presheaf.germ V x hxV v =
          X.presheaf.germ ⊤ x trivial (u : Γ(X, ⊤)) * X.presheaf.germ ⊤ x trivial h ^ N := by
      have h1 := congrArg (X.presheaf.germ V x hxV) hrelV
      simpa only [map_mul, map_pow, TopCat.Presheaf.germ_res_apply] using h1
    obtain ⟨wg, hwg_unit, hcw_germ⟩ :=
      exists_isUnit_eq_mul_of_pow_mul_eq hN hvg hug hhg hrel_germ
    obtain ⟨U₁, hxU₁, w₁, hw₁⟩ := X.presheaf.exists_germ_eq wg
    let V₁ : X.Opens := V ⊓ U₁
    have hxV₁ : x ∈ V₁ := ⟨hxV, hxU₁⟩
    let iV : V₁ ⟶ V := TopologicalSpace.Opens.infLELeft V U₁
    let iU₁ : V₁ ⟶ U₁ := TopologicalSpace.Opens.infLERight V U₁
    have hgerm_eq :
        X.presheaf.germ V₁ x hxV₁ (X.presheaf.map iV.op c) =
          X.presheaf.germ V₁ x hxV₁ (X.presheaf.map V₁.leTop.op h * X.presheaf.map iU₁.op w₁) := by
      simpa only [map_mul, TopCat.Presheaf.germ_res_apply, hw₁] using hcw_germ
    obtain ⟨V₂, hxV₂, k₁, k₂, hk⟩ := X.presheaf.germ_eq x hxV₁ hxV₁ _ _ hgerm_eq
    rw [Subsingleton.elim k₂ k₁] at hk
    let w₂ : Γ(X, V₂) := X.presheaf.map (k₁ ≫ iU₁).op w₁
    let kV : V₂ ⟶ V := k₁ ≫ iV
    have hcw₂ : X.presheaf.map kV.op c = X.presheaf.map V₂.leTop.op h * w₂ := by
      dsimp only [kV, w₂]
      simpa only [map_mul, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hresX] using hk
    have hxW : x ∈ X.basicOpen w₂ := by
      rw [X.mem_basicOpen w₂ x hxV₂, TopCat.Presheaf.germ_res_apply, hw₁]
      exact hwg_unit
    let W : X.Opens := X.basicOpen w₂
    let jW : W ⟶ V₂ := homOfLE (X.basicOpen_le w₂)
    let wW : Γ(X, W) := X.presheaf.map jW.op w₂
    have hwW_unit : IsUnit wW := X.toRingedSpace.isUnit_res_basicOpen w₂
    let σW : Γ(L, W) := wW • L.presheaf.map (jW ≫ kV).op b
    refine ⟨W, hxW, σW, ?_, ?_⟩
    · have hcwW : X.presheaf.map (jW ≫ kV).op c = X.presheaf.map W.leTop.op h * wW := by
        have h1 := congrArg (X.presheaf.map jW.op) hcw₂
        simpa only [map_mul, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hresX] using h1
      calc
        X.presheaf.map W.leTop.op h • σW
          = (X.presheaf.map W.leTop.op h * wW) • L.presheaf.map (jW ≫ kV).op b :=
            smul_smul _ _ _
        _ = X.presheaf.map (jW ≫ kV).op c • L.presheaf.map (jW ≫ kV).op b := by rw [hcwW]
        _ = L.presheaf.map (jW ≫ kV).op (c • b) := (Scheme.Modules.map_smul L _ _ _).symm
        _ = L.presheaf.map (jW ≫ kV).op (L.presheaf.map V.leTop.op t) := by rw [hc]
        _ = L.presheaf.map W.leTop.op t := hresL (jW ≫ kV) t
    · rw [Scheme.Modules.nonvanishingLocus_smul, X.basicOpen_of_isUnit hwW_unit,
        Scheme.Modules.nonvanishingLocus_map, hb]
      exact le_inf le_rfl (le_inf le_rfl (jW ≫ kV).le)
  -- Step 2: Glue the local sections `σW x` using injectivity of `h • _`.
  choose W hxW σW hσW hnvW using hloc
  have hcov : (⊤ : X.Opens) ≤ ⨆ x, W x :=
    fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxW x⟩
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨L.presheaf, L.isSheaf⟩
  have hcompat : TopCat.Presheaf.IsCompatible F.obj W σW := fun x y ↦ by
    let p : W x ⊓ W y ⟶ W x := TopologicalSpace.Opens.infLELeft (W x) (W y)
    let q : W x ⊓ W y ⟶ W y := TopologicalSpace.Opens.infLERight (W x) (W y)
    refine smul_res_injective_of_ne_zero L hh (W x ⊓ W y) ?_
    have hp : X.presheaf.map (W x ⊓ W y).leTop.op h • L.presheaf.map p.op (σW x) =
        L.presheaf.map (W x ⊓ W y).leTop.op t := by
      have h1 := congrArg (L.presheaf.map p.op) (hσW x)
      simpa only [Scheme.Modules.map_smul, hresX, hresL] using h1
    have hq : X.presheaf.map (W x ⊓ W y).leTop.op h • L.presheaf.map q.op (σW y) =
        L.presheaf.map (W x ⊓ W y).leTop.op t := by
      have h1 := congrArg (L.presheaf.map q.op) (hσW y)
      simpa only [Scheme.Modules.map_smul, hresX, hresL] using h1
    exact hp.trans hq.symm
  obtain ⟨σ, hσ, -⟩ :=
    F.existsUnique_gluing' W ⊤ (fun x ↦ (W x).leTop) hcov σW hcompat
  have hmul : h • σ = t :=
    F.eq_of_locally_eq' W ⊤ (fun x ↦ (W x).leTop) hcov (h • σ) t fun x ↦ by
      change L.presheaf.map (W x).leTop.op (h • σ) = L.presheaf.map (W x).leTop.op t
      rw [Scheme.Modules.map_smul, hσ x, hσW x]
  have hnv : L.nonvanishingLocus σ = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hx := hnvW x (hxW x)
    rw [← hσ x, Scheme.Modules.nonvanishingLocus_map] at hx
    exact hx.2
  exact ⟨σ, hnv, hmul⟩

/-- Existence and uniqueness of the nowhere-vanishing global generator `σ` in
`exists_generator_of_tensorPow_eq_mul_pow`. -/
theorem existsUnique_generator_of_tensorPow_eq_mul_pow {X : Scheme.{u}} [IsIntegral X]
    [IsNormalScheme X] (L : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    {N : ℕ} (hN : 0 < N) (e : TauCeti.tensorPow L N ≅ (𝟙_ X.Modules : X.Modules)) (t : Γ(L, ⊤))
    (h : Γ(X, ⊤)) (hh : h ≠ 0) (u : Γ(X, ⊤)ˣ)
    (he : (show Γ(X, ⊤) from
      Scheme.Modules.Hom.app e.hom ⊤ (Scheme.Modules.tensorPowSection t N)) = u * h ^ N) :
    ∃! σ : Γ(L, ⊤), L.nonvanishingLocus σ = ⊤ ∧ h • σ = t := by
  obtain ⟨σ, hnv, hmul⟩ := exists_generator_of_tensorPow_eq_mul_pow L hN e t h hh u he
  exact ⟨σ, ⟨hnv, hmul⟩, fun σ' hσ' ↦ eq_of_smul_eq_of_ne_zero L hh (hσ'.2.trans hmul.symm)⟩

namespace InvertibleSheaf

/-- **Integral-closure root descent for line bundles.** On a normal integral scheme `X`, if
`e : L^{⊗N} ≅ 𝒪_X` (`N > 0`) sends `t^{⊗N}` to `u * h ^ N` (`h ≠ 0`, `u` a global unit), then
`L ≅ InvertibleSheaf.trivial X` via `isoTrivialOfGenerator`. -/
def isoTrivialOfTensorPowEqMulPow {X : Scheme.{u}} [IsIntegral X] [IsNormalScheme X]
    (L : InvertibleSheaf X) {N : ℕ} (hN : 0 < N)
    (e : TauCeti.tensorPow L.obj N ≅ (𝟙_ X.Modules : X.Modules)) (t : Γ(L.obj, ⊤))
    (h : Γ(X, ⊤)) (hh : h ≠ 0) (u : Γ(X, ⊤)ˣ)
    (he : (show Γ(X, ⊤) from
      Scheme.Modules.Hom.app e.hom ⊤ (Scheme.Modules.tensorPowSection t N)) = u * h ^ N) :
    L ≅ AlgebraicGeometry.InvertibleSheaf.trivial X :=
  let hσ := exists_generator_of_tensorPow_eq_mul_pow L.obj hN e t h hh u he
  isoTrivialOfGenerator L hσ.choose hσ.choose_spec.1

end InvertibleSheaf

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
