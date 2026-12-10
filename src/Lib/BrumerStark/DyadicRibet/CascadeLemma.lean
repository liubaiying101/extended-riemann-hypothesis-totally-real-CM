module

public import Lib.General.Groups.RationalGL2.RationalModules
import Mathlib.Tactic.Lemma

/-!
# BS2 §7.5: Downward Cohomological Cascade Lemma (`L735`)

Provides diamond-free polymorphic `B`-subcomodule helpers (`BSubcomodule`, `bSubcomoduleObj`,
`bSubcomoduleIncl`, `bQuotientObj`) and proves the abstract downward-cascade lemma for a chain map
`φ : C ⟶ D` of `ℕ`-indexed chain complexes in `RationalGL2.BMod R`: if `C` is bounded above and
exact in all positive degrees, and every `D.X q` (`q ≥ 1`) is `B`-acyclic, then the induced map
`H¹(B, im(d^C₁)) → H¹(B, im(d^D₁))` is zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Lib.BrumerStark.DyadicRibet

section BorelSubcomoduleHelpers

universe u

variable (R : Type u) [CommRing R]

/-- `B`-subcomodule of `M : BMod R` (polymorphic in `R` to avoid `ℤ`-module diamonds). -/
abbrev BSubcomodule (M : RationalGL2.BMod R) : Type u :=
  TauCeti.Subcomodule R (RationalGL2.OB R) M

/-- `B`-module object attached to a `B`-subcomodule `N` of `M`. -/
def bSubcomoduleObj {M : RationalGL2.BMod R} (N : BSubcomodule R M) : RationalGL2.BMod R :=
  TauCeti.ComoduleCat.of R (RationalGL2.OB R) N

/-- Inclusion morphism `N₁ ⟶ N₂` in `BMod R` for nested `B`-subcomodules `N₁ ≤ N₂`. -/
def bSubcomoduleIncl {M : RationalGL2.BMod R} {N₁ N₂ : BSubcomodule R M} (h : N₁ ≤ N₂) :
    bSubcomoduleObj R N₁ ⟶ bSubcomoduleObj R N₂ :=
  TauCeti.ComoduleCat.ofHom R (RationalGL2.OB R) (TauCeti.Subcomodule.inclusion h)

/-- Quotient `B`-module `M / N` in `BMod R` for a `B`-subcomodule `N` of `M`. -/
def bQuotientObj {M : RationalGL2.BMod R} (N : BSubcomodule R M) : RationalGL2.BMod R :=
  letI := N.instComoduleQuotient
  TauCeti.ComoduleCat.of R (RationalGL2.OB R) ((M : Type u) ⧸ N.toSubmodule)

/-- Coaction membership predicate for an `R`-submodule `S ≤ M` to form a `BSubcomodule`. -/
def IsBSubcomodule {M : RationalGL2.BMod R} (S : Submodule R M) : Prop :=
  ∀ ⦃m : M⦄, m ∈ S →
    TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R) (M := M) m ∈
      LinearMap.range (TensorProduct.map S.subtype
        (LinearMap.id : RationalGL2.OB R →ₗ[R] RationalGL2.OB R))

/-- Construct a `BSubcomodule` from a submodule satisfying `IsBSubcomodule`. -/
def mkBSubcomodule {M : RationalGL2.BMod R} (S : Submodule R M) (hS : IsBSubcomodule R S) :
    BSubcomodule R M where
  carrier := S
  coact_mem' := hS

end BorelSubcomoduleHelpers

section Cascade

/-- Transfer positive-degree exactness from an `S`-module chain complex `C_S` to a `BMod ℤ`
chain complex `C_B` along degreewise `ℤ`-linear equivalences commuting with the differentials. -/
private theorem exactAt_bmod_of_addEquiv {R S : Type} [CommRing R] [CommRing S]
    (C_B : ChainComplex (RationalGL2.BMod R) ℕ) (C_S : ChainComplex (ModuleCat.{0} S) ℕ)
    (e : ∀ q : ℕ, (C_B.X q : Type) ≃+ (C_S.X q : Type))
    (hcomm : ∀ (q : ℕ) (x : C_B.X (q + 1)),
      e q ((C_B.d (q + 1) q) x) = (C_S.d (q + 1) q).hom (e (q + 1) x))
    (q : ℕ) (hex : C_S.ExactAt (q + 1)) :
    C_B.ExactAt (q + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (q + 2) (q + 1) q (by simp) (by simp)] at hex ⊢
  refine (ShortComplex.comoduleCat_exact_iff_function_exact _).mpr ?_
  rw [ShortComplex.moduleCat_exact_iff] at hex
  intro x
  refine ⟨fun hx => ?_, ?_⟩
  · have hx' : (C_B.d (q + 1) q) x = 0 := hx
    have hzero : (C_S.d (q + 1) q).hom (e (q + 1) x) = 0 := by
      rw [← hcomm q x, hx', AddEquiv.map_zero]
    obtain ⟨y', hy'⟩ := hex (e (q + 1) x) hzero
    refine ⟨(e (q + 2)).symm y', (e (q + 1)).injective ?_⟩
    change e (q + 1) ((C_B.d (q + 2) (q + 1)) ((e (q + 2)).symm y')) = e (q + 1) x
    rw [hcomm (q + 1), AddEquiv.apply_symm_apply]
    exact hy'
  · rintro ⟨y, rfl⟩
    exact congrArg (fun f => f y) (C_B.d_comp_d (q + 2) (q + 1) q)

/-- Transfer positive-degree exactness from an `S`-module chain complex `C_S` to a `BMod ℤ`
chain complex `C_B` along degreewise `ℤ`-linear equivalences commuting with the differentials. -/
theorem exactAt_bmod_of_linearEquiv {S : Type} [CommRing S]
    (C_B : ChainComplex (RationalGL2.BMod ℤ) ℕ) (C_S : ChainComplex (ModuleCat.{0} S) ℕ)
    (e : ∀ q : ℕ, (C_B.X q : Type) ≃ₗ[ℤ] (C_S.X q : Type))
    (hcomm : ∀ (q : ℕ) (x : C_B.X (q + 1)),
      e q ((C_B.d (q + 1) q) x) = (C_S.d (q + 1) q).hom (e (q + 1) x))
    (q : ℕ) (hex : C_S.ExactAt (q + 1)) :
    C_B.ExactAt (q + 1) :=
  exactAt_bmod_of_addEquiv C_B C_S (fun q => (e q).toAddEquiv) hcomm q hex

/-- Helper: if `D.X q` has vanishing `H^q(B, D.X q)`, then the connecting map
`H^q(B, I^D_q) → H^{q+1}(B, K^D_q)` for `0 → K^D_q → D.X q → I^D_q → 0` is a monomorphism. -/
theorem mono_connecting_of_acyclic (R : Type) [CommRing R]
    {S : ShortComplex (RationalGL2.BMod R)} (hS : S.ShortExact)
    (q : ℕ) (hacyc : Subsingleton (RationalGL2.borelCohomology R S.X₂ q)) :
    Mono (TauCeti.Comodule.Cohomology.δ hS q (q + 1) rfl) := by
  refine TauCeti.Comodule.Cohomology.mono_δ_of_isZero hS q ?_
  rw [Limits.IsZero.iff_id_eq_zero]
  ext x
  exact Subsingleton.elim _ _

private noncomputable def diffKer (R : Type) [CommRing R]
    (A : ChainComplex (RationalGL2.BMod R) ℕ) (q : ℕ) : BSubcomodule R (A.X (q + 1)) :=
  TauCeti.Comodule.Hom.ker (A.d (q + 1) q)

private noncomputable def diffIm (R : Type) [CommRing R]
    (A : ChainComplex (RationalGL2.BMod R) ℕ) (q : ℕ) : BSubcomodule R (A.X q) :=
  TauCeti.Comodule.Hom.range (A.d (q + 1) q)

private lemma mem_diffKer (R : Type) [CommRing R]
    (A : ChainComplex (RationalGL2.BMod R) ℕ) (q : ℕ) (x : A.X (q + 1)) :
    x ∈ diffKer R A q ↔ (A.d (q + 1) q) x = 0 :=
  TauCeti.Comodule.Hom.mem_ker

private lemma mem_diffIm (R : Type) [CommRing R]
    (A : ChainComplex (RationalGL2.BMod R) ℕ) (q : ℕ) (z : A.X q) :
    z ∈ diffIm R A q ↔ ∃ y : A.X (q + 1), (A.d (q + 1) q) y = z :=
  TauCeti.Comodule.Hom.mem_range

private noncomputable def mkSubHom (R : Type) [CommRing R]
    {M N : RationalGL2.BMod R} (f : M ⟶ N) (P : BSubcomodule R N)
    (hf : ∀ m : M, f m ∈ P) : M ⟶ bSubcomoduleObj R P :=
  f.codRestrict P hf

private noncomputable def diffIncl (R : Type) [CommRing R]
    {M : RationalGL2.BMod R} (P : BSubcomodule R M) :
    bSubcomoduleObj R P ⟶ M :=
  TauCeti.Subcomodule.subtype P

private lemma mkSubHom_comp_diffIncl (R : Type) [CommRing R]
    {M N : RationalGL2.BMod R} (f : M ⟶ N) (P : BSubcomodule R N)
    (hf : ∀ m : M, f m ∈ P) :
    mkSubHom R f P hf ≫ diffIncl R P = f :=
  TauCeti.Comodule.Hom.subtype_comp_codRestrict f P hf

private lemma mkSubHom_comp_diffIncl_assoc (R : Type) [CommRing R]
    {M N Z : RationalGL2.BMod R} (f : M ⟶ N) (P : BSubcomodule R N)
    (hf : ∀ m : M, f m ∈ P) (g : N ⟶ Z) :
    mkSubHom R f P hf ≫ diffIncl R P ≫ g = f ≫ g := by
  rw [← Category.assoc, mkSubHom_comp_diffIncl]

private lemma bSubcomoduleIncl_comp_diffIncl (R : Type) [CommRing R]
    {M : RationalGL2.BMod R} {N P : BSubcomodule R M} (h : N ≤ P) :
    bSubcomoduleIncl R h ≫ diffIncl R P = diffIncl R N := by
  ext x
  let x' : N := x
  change (TauCeti.Subcomodule.subtype P) ((TauCeti.Subcomodule.inclusion h) x') =
    (TauCeti.Subcomodule.subtype N) x'
  rw [TauCeti.Subcomodule.subtype_apply, TauCeti.Subcomodule.subtype_apply,
    TauCeti.Subcomodule.inclusion_apply, Submodule.coe_inclusion]

private lemma diffIncl_mem (R : Type) [CommRing R]
    {M : RationalGL2.BMod R} (P : BSubcomodule R M) (x : bSubcomoduleObj R P) :
    diffIncl R P x ∈ P := by
  let x' : P := x
  change (TauCeti.Subcomodule.subtype P) x' ∈ P
  rw [TauCeti.Subcomodule.subtype_apply]
  exact x'.property

private lemma diffIncl_mono (R : Type) [CommRing R]
    {M : RationalGL2.BMod R} (P : BSubcomodule R M) :
    Mono (diffIncl R P) :=
  (forget₂ (RationalGL2.BMod R) (ModuleCat.{0} R)).mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).2 (TauCeti.Subcomodule.subtype_injective P))

private noncomputable def diffShortComplex (R : Type) [CommRing R]
    (A : ChainComplex (RationalGL2.BMod R) ℕ) (q : ℕ) :
    ShortComplex (RationalGL2.BMod R) where
  X₁ := bSubcomoduleObj R (diffKer R A q)
  X₂ := A.X (q + 1)
  X₃ := bSubcomoduleObj R (diffIm R A q)
  f := diffIncl R (diffKer R A q)
  g := mkSubHom R (A.d (q + 1) q) (diffIm R A q) (fun m => (mem_diffIm R A q _).mpr ⟨m, rfl⟩)
  zero := by
    have := diffIncl_mono R (diffIm R A q)
    rw [← cancel_mono (diffIncl R (diffIm R A q)), Category.assoc, mkSubHom_comp_diffIncl,
      Limits.zero_comp]
    ext x
    rw [TauCeti.ComoduleCat.comp_apply, TauCeti.ComoduleCat.zero_apply]
    exact (mem_diffKer R A q _).mp (diffIncl_mem R (diffKer R A q) x)

private theorem diffShortComplex_shortExact (R : Type) [CommRing R]
    (A : ChainComplex (RationalGL2.BMod R) ℕ) (q : ℕ) :
    (diffShortComplex R A q).ShortExact := by
  refine TauCeti.ComoduleCat.shortComplex_shortExact (diffShortComplex R A q) ?_ ?_ ?_
  · intro y
    refine ⟨fun hy => ?_, ?_⟩
    · have hy0 : (A.d (q + 1) q) y = 0 := by
        have h := congrArg (fun f => f y) (mkSubHom_comp_diffIncl R (A.d (q + 1) q) (diffIm R A q)
          (fun m => (mem_diffIm R A q _).mpr ⟨m, rfl⟩))
        have hy' : (diffShortComplex R A q).g y = (0 : bSubcomoduleObj R (diffIm R A q)) := hy
        change diffIncl R (diffIm R A q) ((diffShortComplex R A q).g y) = (A.d (q + 1) q) y at h
        rw [← h, hy', map_zero]
      refine ⟨⟨y, (mem_diffKer R A q y).mpr hy0⟩, ?_⟩
      exact TauCeti.Subcomodule.subtype_apply (diffKer R A q) _
    · rintro ⟨x, rfl⟩
      change ((diffShortComplex R A q).f ≫ (diffShortComplex R A q).g) x = 0
      rw [(diffShortComplex R A q).zero, TauCeti.ComoduleCat.zero_apply]
  · exact TauCeti.Subcomodule.subtype_injective (diffKer R A q)
  · rintro ⟨z, hz⟩
    obtain ⟨y, hy⟩ := (mem_diffIm R A q z).mp hz
    refine ⟨y, ?_⟩
    apply (TauCeti.Subcomodule.subtype_injective (diffIm R A q))
    have h := congrArg (fun f => f y) (mkSubHom_comp_diffIncl R (A.d (q + 1) q) (diffIm R A q)
      (fun m => (mem_diffIm R A q _).mpr ⟨m, rfl⟩))
    change diffIncl R (diffIm R A q) ((diffShortComplex R A q).g y) = (A.d (q + 1) q) y at h
    exact h.trans (hy.trans (TauCeti.Subcomodule.subtype_apply (diffIm R A q) ⟨z, hz⟩).symm)

private noncomputable def φKer (R : Type) [CommRing R]
    {C D : ChainComplex (RationalGL2.BMod R) ℕ} (φ : C ⟶ D) (q : ℕ) :
    bSubcomoduleObj R (diffKer R C q) ⟶ bSubcomoduleObj R (diffKer R D q) :=
  mkSubHom R (diffIncl R (diffKer R C q) ≫ φ.f (q + 1)) (diffKer R D q) fun x => by
    rw [mem_diffKer, TauCeti.ComoduleCat.comp_apply]
    have hcomm := congrArg (fun f => f (diffIncl R (diffKer R C q) x)) (φ.comm (q + 1) q)
    have hx0 : (C.d (q + 1) q) (diffIncl R (diffKer R C q) x) = 0 :=
      (mem_diffKer R C q _).mp (diffIncl_mem R (diffKer R C q) x)
    change (D.d (q + 1) q) ((φ.f (q + 1)) (diffIncl R (diffKer R C q) x)) = 0
    change (D.d (q + 1) q) ((φ.f (q + 1)) (diffIncl R (diffKer R C q) x)) =
      (φ.f q) ((C.d (q + 1) q) (diffIncl R (diffKer R C q) x)) at hcomm
    rw [hcomm, hx0, map_zero]

private noncomputable def φIm (R : Type) [CommRing R]
    {C D : ChainComplex (RationalGL2.BMod R) ℕ} (φ : C ⟶ D) (q : ℕ) :
    bSubcomoduleObj R (diffIm R C q) ⟶ bSubcomoduleObj R (diffIm R D q) :=
  mkSubHom R (diffIncl R (diffIm R C q) ≫ φ.f q) (diffIm R D q) fun z => by
    obtain ⟨y, hy⟩ := (mem_diffIm R C q (diffIncl R (diffIm R C q) z)).mp
      (diffIncl_mem R (diffIm R C q) z)
    rw [mem_diffIm, TauCeti.ComoduleCat.comp_apply, ← hy]
    exact ⟨(φ.f (q + 1)) y, congrArg (fun f => f y) (φ.comm (q + 1) q)⟩

private noncomputable def φShortComplex (R : Type) [CommRing R]
    {C D : ChainComplex (RationalGL2.BMod R) ℕ} (φ : C ⟶ D) (q : ℕ) :
    diffShortComplex R C q ⟶ diffShortComplex R D q where
  τ₁ := φKer R φ q
  τ₂ := φ.f (q + 1)
  τ₃ := φIm R φ q
  comm₁₂ := mkSubHom_comp_diffIncl R (diffIncl R (diffKer R C q) ≫ φ.f (q + 1)) (diffKer R D q) _
  comm₂₃ := by
    dsimp only [diffShortComplex]
    have := diffIncl_mono R (diffIm R D q)
    rw [← cancel_mono (diffIncl R (diffIm R D q)), Category.assoc, Category.assoc]
    rw [mkSubHom_comp_diffIncl, φIm, mkSubHom_comp_diffIncl, ← Category.assoc,
      mkSubHom_comp_diffIncl]
    exact φ.comm (q + 1) q

private lemma diffKer_le_diffIm (R : Type) [CommRing R]
    {C : ChainComplex (RationalGL2.BMod R) ℕ} (hC : ∀ q : ℕ, C.ExactAt (q + 1)) (q : ℕ) :
    diffKer R C q ≤ diffIm R C (q + 1) := by
  intro x hx
  have hex := hC q
  rw [HomologicalComplex.exactAt_iff' _ (q + 2) (q + 1) q (by simp) (by simp)] at hex
  have hex' := (ShortComplex.comoduleCat_exact_iff_function_exact _).mp hex
  obtain ⟨y, hy⟩ := (hex' x).mp ((mem_diffKer R C q x).mp hx)
  exact (mem_diffIm R C (q + 1) x).mpr ⟨y, hy⟩

private lemma diffIm_le_diffKer (R : Type) [CommRing R]
    (D : ChainComplex (RationalGL2.BMod R) ℕ) (q : ℕ) :
    diffIm R D (q + 1) ≤ diffKer R D q := by
  intro x hx
  obtain ⟨y, rfl⟩ := (mem_diffIm R D (q + 1) x).mp hx
  rw [mem_diffKer]
  exact congrArg (fun f => f y) (D.d_comp_d (q + 2) (q + 1) q)

/-- **BS2 §7.5 Downward Cascade (`L735`)**: for a chain map `φ : C ⟶ D` in `BMod R` with
`C.X 0 = D.X 0 = X0`, `φ.f 0 = id`, `im(d^C₁) = J'`, `im(d^D₁) = J`, if `C` is bounded above and
exact in degrees `≥ 1`, and every `D.X q` (`q ≥ 1`) is `B`-acyclic, then `H¹(B, J') → H¹(B, J)` is
zero. -/
theorem cascade_borelH1_eq_zero (R : Type) [CommRing R] (X0 : RationalGL2.BMod R)
    (C D : ChainComplex (RationalGL2.BMod R) ℕ) (φ : C ⟶ D) (N : ℕ)
    (hC_vanish : ∀ q : ℕ, N < q → Subsingleton (C.X q))
    (hC_exact : ∀ q : ℕ, C.ExactAt (q + 1))
    (hD_acyc : ∀ q : ℕ, 1 ≤ q → ∀ i : ℕ, 1 ≤ i →
      Subsingleton (RationalGL2.borelCohomology R (D.X q) i))
    (J' J : BSubcomodule R X0)
    (hJ'J : J' ≤ J)
    (hC0 : C.X 0 = X0) (hD0 : D.X 0 = X0)
    (hφ0 : φ.f 0 = eqToHom (hC0.trans hD0.symm))
    (hImC : LinearMap.range (RationalGL2.toBLinearMap R (C.d 1 0 ≫ eqToHom hC0)) = J'.toSubmodule)
    (hImD : LinearMap.range (RationalGL2.toBLinearMap R (D.d 1 0 ≫ eqToHom hD0)) = J.toSubmodule) :
    (RationalGL2.borelCohomologyFunctor R 1).map (bSubcomoduleIncl R hJ'J) = 0 := by
  have hstep : ∀ k : ℕ, ∀ q : ℕ, N ≤ q + k →
      (RationalGL2.borelCohomologyFunctor R (q + 1)).map (φIm R φ q) = 0 := by
    intro k
    induction k with
    | zero =>
      intro q hq
      have hsub : Subsingleton (C.X (q + 1)) := hC_vanish (q + 1) (by omega)
      have hzero : φIm R φ q = 0 := by
        have := diffIncl_mono R (diffIm R D q)
        rw [← cancel_mono (diffIncl R (diffIm R D q)), Limits.zero_comp]
        rw [φIm, mkSubHom_comp_diffIncl]
        ext z
        obtain ⟨y, hy⟩ := (mem_diffIm R C q (diffIncl R (diffIm R C q) z)).mp
          (diffIncl_mem R (diffIm R C q) z)
        have hy0 : y = 0 := Subsingleton.elim y 0
        rw [TauCeti.ComoduleCat.comp_apply, ← hy, hy0, map_zero, map_zero,
          TauCeti.ComoduleCat.zero_apply]
      rw [hzero, Functor.map_zero]
    | succ k ih =>
      intro q hq
      have ih_next := ih (q + 1) (by omega)
      have hker_fac : φKer R φ q =
          bSubcomoduleIncl R (diffKer_le_diffIm R hC_exact q) ≫
            φIm R φ (q + 1) ≫ bSubcomoduleIncl R (diffIm_le_diffKer R D q) := by
        have := diffIncl_mono R (diffKer R D q)
        rw [← cancel_mono (diffIncl R (diffKer R D q)), Category.assoc, Category.assoc]
        rw [φKer, mkSubHom_comp_diffIncl, bSubcomoduleIncl_comp_diffIncl, φIm,
          mkSubHom_comp_diffIncl, ← Category.assoc, bSubcomoduleIncl_comp_diffIncl]
      have hker0 : (RationalGL2.borelCohomologyFunctor R (q + 2)).map (φKer R φ q) = 0 := by
        rw [hker_fac, Functor.map_comp, Functor.map_comp, ih_next, Limits.zero_comp,
          Limits.comp_zero]
      have hker0' :
          (RationalGL2.borelCohomologyFunctor R (q + 2)).map (φShortComplex R φ q).τ₁ = 0 :=
        hker0
      have hnat := TauCeti.Comodule.Cohomology.δ_naturality
        (diffShortComplex_shortExact R C q) (diffShortComplex_shortExact R D q)
        (φShortComplex R φ q) (q + 1) (q + 2) rfl
      have hzero_comp :
          (RationalGL2.borelCohomologyFunctor R (q + 1)).map (φShortComplex R φ q).τ₃ ≫
            TauCeti.Comodule.Cohomology.δ (diffShortComplex_shortExact R D q) (q + 1) (q + 2) rfl =
          0 := by
        rw [← hnat]
        exact (congrArg _ hker0').trans (Limits.comp_zero)
      have hzero_comp' :
          (RationalGL2.borelCohomologyFunctor R (q + 1)).map (φIm R φ q) ≫
            TauCeti.Comodule.Cohomology.δ (diffShortComplex_shortExact R D q) (q + 1) (q + 2) rfl =
          0 :=
        hzero_comp
      have hmono : Mono (TauCeti.Comodule.Cohomology.δ
          (diffShortComplex_shortExact R D q) (q + 1) (q + 2) rfl) :=
        mono_connecting_of_acyclic R (diffShortComplex_shortExact R D q) (q + 1)
          (hD_acyc (q + 1) (by omega) (q + 1) (by omega))
      exact (cancel_mono (TauCeti.Comodule.Cohomology.δ
        (diffShortComplex_shortExact R D q) (q + 1) (q + 2) rfl)).mp
        (hzero_comp'.trans (Limits.zero_comp).symm)
  have h0 : (RationalGL2.borelCohomologyFunctor R 1).map (φIm R φ 0) = 0 :=
    hstep N 0 (by omega)
  let eC : bSubcomoduleObj R J' ⟶ bSubcomoduleObj R (diffIm R C 0) :=
    mkSubHom R (diffIncl R J' ≫ eqToHom hC0.symm) (diffIm R C 0) fun x => by
      have hx : diffIncl R J' x ∈ J'.toSubmodule :=
        TauCeti.Subcomodule.mem_toSubmodule.mpr (diffIncl_mem R J' x)
      rw [← hImC] at hx
      obtain ⟨y, hy⟩ := hx
      rw [mem_diffIm, TauCeti.ComoduleCat.comp_apply]
      refine ⟨y, ?_⟩
      change (eqToHom hC0) ((C.d 1 0) y) = diffIncl R J' x at hy
      rw [← hy]
      exact (congrArg (fun f => f ((C.d 1 0) y))
        (by simp : eqToHom hC0 ≫ eqToHom hC0.symm = 𝟙 (C.X 0))).symm
  let eD : bSubcomoduleObj R (diffIm R D 0) ⟶ bSubcomoduleObj R J :=
    mkSubHom R (diffIncl R (diffIm R D 0) ≫ eqToHom hD0) J fun z => by
      obtain ⟨y, hy⟩ := (mem_diffIm R D 0 (diffIncl R (diffIm R D 0) z)).mp
        (diffIncl_mem R (diffIm R D 0) z)
      rw [← TauCeti.Subcomodule.mem_toSubmodule, ← hImD, TauCeti.ComoduleCat.comp_apply]
      refine ⟨y, ?_⟩
      change (eqToHom hD0) ((D.d 1 0) y) = (eqToHom hD0) (diffIncl R (diffIm R D 0) z)
      rw [hy]
  have hfac : bSubcomoduleIncl R hJ'J = eC ≫ φIm R φ 0 ≫ eD := by
    have := diffIncl_mono R J
    rw [← cancel_mono (diffIncl R J)]
    simp only [Category.assoc, bSubcomoduleIncl_comp_diffIncl, eD, eC, φIm,
      mkSubHom_comp_diffIncl, mkSubHom_comp_diffIncl_assoc]
    rw [hφ0, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hfac, Functor.map_comp, Functor.map_comp, h0, Limits.zero_comp, Limits.comp_zero]

end Cascade

end Lib.BrumerStark.DyadicRibet
