module

public import Lib.General.Groups.RationalGL2.HochschildDerivedComparison
public import Lib.General.Groups.RationalGL2.InductionCofree
public import Lib.General.Groups.RationalGL2.TensorIdentity
import Lib.General.Groups.RationalGL2.RightDerivedNaturality
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives

/-!
# Induction `Ind_B^{GL₂}`, costandard/Weyl modules, and the derived tensor identity

Re-exports `InductionCofree` and `TensorIdentity` and establishes the natural derived tensor
identity `Rⁱ Ind_B^{GL₂}(V|_B ⊗ M) ≅ V ⊗ Rⁱ Ind_B^{GL₂}(M)`.

The homological core is an abstract dimension-shifting argument (`ShiftData`): given a
left exact additive functor `F`, functorial `F`-acyclic embeddings `M ↪ J M`, and exact
endofunctors `TB`, `TG` with a natural isomorphism `TG ∘ F ≅ F ∘ TB`, one obtains isomorphisms
`RⁱF ∘ TB ≅ TG ∘ RⁱF` compatible with natural transformations of the pair `(TB, TG)`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

section DimensionShift

private lemma exact_mk_mono {E : Type*} [Category E] [Preadditive E] [Limits.HasZeroObject E]
    {S : ShortComplex E} (hex : S.Exact) (hf : S.f = 0) : Mono S.g :=
  (ShortComplex.exact_iff_mono S hf).1 hex

private lemma exact_mk_epi {E : Type*} [Category E] [Preadditive E] [Limits.HasZeroObject E]
    {S : ShortComplex E} (hex : S.Exact) (hg : S.g = 0) : Epi S.f :=
  (ShortComplex.exact_iff_epi S hg).1 hex

private noncomputable def isoOfExactCokernel {E : Type*} [Category E] [Preadditive E] [Balanced E]
    {S₁ S₂ : ShortComplex E} (hex₁ : S₁.Exact) (hex₂ : S₂.Exact)
    (hδ₁ : Epi S₁.g) (hδ₂ : Epi S₂.g) (e : S₁.X₂ ≅ S₂.X₂)
    (h12 : S₁.f ≫ e.hom ≫ S₂.g = 0) (h21 : S₂.f ≫ e.inv ≫ S₁.g = 0) : S₁.X₃ ≅ S₂.X₃ where
  hom := hex₁.desc (e.hom ≫ S₂.g) h12
  inv := hex₂.desc (e.inv ≫ S₁.g) h21
  hom_inv_id := by
    rw [← cancel_epi S₁.g, ← Category.assoc, hex₁.g_desc, Category.assoc, hex₂.g_desc,
      Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := by
    rw [← cancel_epi S₂.g, ← Category.assoc, hex₂.g_desc, Category.assoc, hex₁.g_desc,
      Iso.inv_hom_id_assoc, Category.comp_id]

private lemma isoOfExactCokernel_hom {E : Type*} [Category E] [Preadditive E] [Balanced E]
    {S₁ S₂ : ShortComplex E} (hex₁ : S₁.Exact) (hex₂ : S₂.Exact)
    (hδ₁ : Epi S₁.g) (hδ₂ : Epi S₂.g) (e : S₁.X₂ ≅ S₂.X₂)
    (h12 : S₁.f ≫ e.hom ≫ S₂.g = 0) (h21 : S₂.f ≫ e.inv ≫ S₁.g = 0) :
    S₁.g ≫ (isoOfExactCokernel hex₁ hex₂ hδ₁ hδ₂ e h12 h21).hom = e.hom ≫ S₂.g :=
  hex₁.g_desc (e.hom ≫ S₂.g) h12

private lemma eq_of_epi_δ_square {E : Type*} [Category E]
    {A A' B B' X X' Y Y' : E} (δV : A ⟶ B) (hEpi : Epi δV)
    {φ₁ : B ⟶ B'} {eW : B' ⟶ X'} {eV : B ⟶ X} {gF : X ⟶ X'}
    {φ₃ : A ⟶ A'} {δW : A' ⟶ B'} {eA : A ⟶ Y} {eA' : A' ⟶ Y'} {gD : Y ⟶ Y'}
    {δ : Y ⟶ X} {δ' : Y' ⟶ X'}
    (hnat : δV ≫ φ₁ = φ₃ ≫ δW) (hW : δW ≫ eW = eA' ≫ δ') (hV : δV ≫ eV = eA ≫ δ)
    (hprev : φ₃ ≫ eA' = eA ≫ gD) (hnatG : gD ≫ δ' = δ ≫ gF) :
    φ₁ ≫ eW = eV ≫ gF := by
  rw [← cancel_epi δV, ← Category.assoc, hnat, Category.assoc, hW, ← Category.assoc δV, hV,
    ← Category.assoc, hprev, Category.assoc, Category.assoc, hnatG]

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [EnoughInjectives C]

private lemma isIso_rightDerivedδ_of_isZero (F : C ⥤ D) [F.Additive] {S : ShortComplex C}
    (hS : S.ShortExact) (n : ℕ)
    (h1 : Limits.IsZero ((F.rightDerived (n + 1)).obj S.X₂))
    (h2 : Limits.IsZero ((F.rightDerived (n + 2)).obj S.X₂)) :
    IsIso (rightDerivedδ F hS (n + 1)) := by
  have hδ := rightDerivedδ_exact F hS (n + 1)
  have : Mono (rightDerivedδ F hS (n + 1)) := exact_mk_mono hδ.2.2.1 (h1.eq_of_src _ _)
  have : Epi (rightDerivedδ F hS (n + 1)) := exact_mk_epi hδ.2.2.2 (h2.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Functorial monomorphisms `ι M : M ⟶ J M` into objects acyclic for `F`. -/
private structure AcyclicEmbedding (F : C ⥤ D) [F.Additive] where
  J : C → C
  ι : ∀ M : C, M ⟶ J M
  mono_ι : ∀ M : C, Mono (ι M)
  isZero : ∀ (M : C) (n : ℕ), Limits.IsZero ((F.rightDerived (n + 1)).obj (J M))

variable {F : C ⥤ D} [F.Additive]

private noncomputable abbrev AcyclicEmbedding.sc (r : AcyclicEmbedding F) (M : C) :
    ShortComplex C :=
  ShortComplex.mk (r.ι M) (Limits.cokernel.π (r.ι M)) (Limits.cokernel.condition _)

private lemma AcyclicEmbedding.shortExact (r : AcyclicEmbedding F) (M : C) : (r.sc M).ShortExact :=
  { exact := ShortComplex.exact_cokernel (r.ι M), mono_f := r.mono_ι M,
    epi_g := inferInstanceAs (Epi (Limits.cokernel.π (r.ι M))) }

private lemma AcyclicEmbedding.epi_δ (r : AcyclicEmbedding F) (M : C) :
    Epi (rightDerivedδ F (r.shortExact M) 0) :=
  exact_mk_epi (rightDerivedδ_exact F (r.shortExact M) 0).2.2.2 ((r.isZero M 0).eq_of_tgt _ _)

/-- Dimension-shifting data for a pair of endofunctors `TB`, `TG` relative to `F`. -/
private structure ShiftData (r : AcyclicEmbedding F) (TB : C ⥤ C)
    (TG : D ⥤ D) [TB.PreservesZeroMorphisms] [TG.PreservesZeroMorphisms] where
  isZero_T : ∀ (M : C) (n : ℕ), Limits.IsZero ((F.rightDerived (n + 1)).obj (TB.obj (r.J M)))
  shortExact_T : ∀ M : C, ((r.sc M).map TB).ShortExact
  exact_TG : ∀ {S : ShortComplex D}, S.Exact → (S.map TG).Exact
  epi_TG : ∀ {X Y : D} (g : X ⟶ Y), Epi g → Epi (TG.map g)
  t : ∀ M : C, TG.obj (F.obj M) ⟶ F.obj (TB.obj M)
  isIso_t : ∀ M : C, IsIso (t M)
  t_nat : ∀ {M N : C} (g : M ⟶ N), TG.map (F.map g) ≫ t N = t M ≫ F.map (TB.map g)

variable {TB : C ⥤ C} {TG : D ⥤ D} [TB.PreservesZeroMorphisms] [TG.PreservesZeroMorphisms]

private lemma ShiftData.epi_δT {r : AcyclicEmbedding F} (d : ShiftData r TB TG)
    (M : C) : Epi (rightDerivedδ F (d.shortExact_T M) 0) :=
  exact_mk_epi (rightDerivedδ_exact F (d.shortExact_T M) 0).2.2.2
    ((d.isZero_T M 0).eq_of_tgt _ _)

variable [Limits.PreservesFiniteLimits F]

private noncomputable def ShiftData.e₀ {r : AcyclicEmbedding F} (d : ShiftData r TB TG) (M : C) :
    (F.rightDerived 0).obj (TB.obj M) ≅ TG.obj ((F.rightDerived 0).obj M) :=
  have := d.isIso_t M
  F.rightDerivedZeroIsoSelf.app (TB.obj M) ≪≫ (asIso (d.t M)).symm ≪≫
    TG.mapIso (F.rightDerivedZeroIsoSelf.symm.app M)

private lemma ShiftData.e₀_nat {r : AcyclicEmbedding F} (d : ShiftData r TB TG)
    {M N : C} (g : M ⟶ N) :
    (F.rightDerived 0).map (TB.map g) ≫ (d.e₀ N).hom =
      (d.e₀ M).hom ≫ TG.map ((F.rightDerived 0).map g) := by
  have := d.isIso_t
  have h1 := F.rightDerivedZeroIsoSelf.hom.naturality (TB.map g)
  have h2 : F.map (TB.map g) ≫ inv (d.t N) = inv (d.t M) ≫ TG.map (F.map g) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, d.t_nat]
  have h3 := F.rightDerivedZeroIsoSelf.inv.naturality g
  change (F.rightDerived 0).map (TB.map g) ≫ F.rightDerivedZeroIsoSelf.hom.app (TB.obj N) ≫
      inv (d.t N) ≫ TG.map (F.rightDerivedZeroIsoSelf.inv.app N) =
    (F.rightDerivedZeroIsoSelf.hom.app (TB.obj M) ≫ inv (d.t M) ≫
      TG.map (F.rightDerivedZeroIsoSelf.inv.app M)) ≫ TG.map ((F.rightDerived 0).map g)
  rw [reassoc_of% h1, reassoc_of% h2, ← TG.map_comp, h3, TG.map_comp]
  simp only [Category.assoc]

private lemma ShiftData.e₀_natural {r : AcyclicEmbedding F} (d : ShiftData r TB TG)
    {TB' : C ⥤ C} {TG' : D ⥤ D} [TB'.PreservesZeroMorphisms]
    [TG'.PreservesZeroMorphisms] (d' : ShiftData r TB' TG') (α : TB ⟶ TB') (β : TG ⟶ TG')
    (h : ∀ M : C, β.app (F.obj M) ≫ d'.t M = d.t M ≫ F.map (α.app M)) (M : C) :
    (F.rightDerived 0).map (α.app M) ≫ (d'.e₀ M).hom =
      (d.e₀ M).hom ≫ β.app ((F.rightDerived 0).obj M) := by
  have := d.isIso_t
  have := d'.isIso_t
  have h1 := F.rightDerivedZeroIsoSelf.hom.naturality (α.app M)
  have h2 : F.map (α.app M) ≫ inv (d'.t M) = inv (d.t M) ≫ β.app (F.obj M) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, h]
  have h3 := β.naturality (F.rightDerivedZeroIsoSelf.inv.app M)
  change (F.rightDerived 0).map (α.app M) ≫ F.rightDerivedZeroIsoSelf.hom.app (TB'.obj M) ≫
      inv (d'.t M) ≫ TG'.map (F.rightDerivedZeroIsoSelf.inv.app M) =
    (F.rightDerivedZeroIsoSelf.hom.app (TB.obj M) ≫ inv (d.t M) ≫
      TG.map (F.rightDerivedZeroIsoSelf.inv.app M)) ≫ β.app ((F.rightDerived 0).obj M)
  rw [reassoc_of% h1, reassoc_of% h2, ← h3]
  simp only [Category.assoc]

private lemma ShiftData.comp_e₀_comp_δ {r : AcyclicEmbedding F} (d : ShiftData r TB TG) (M : C) :
    (F.rightDerived 0).map (TB.map (r.sc M).g) ≫ (d.e₀ (r.sc M).X₃).hom ≫
      TG.map (rightDerivedδ F (r.shortExact M) 0) = 0 := by
  have h := (rightDerivedδ_exact F (r.shortExact M) 0).1
  rw [← Category.assoc, d.e₀_nat, Category.assoc, ← TG.map_comp, h, TG.map_zero,
    Limits.comp_zero]

private lemma ShiftData.comp_e₀_inv_comp_δT {r : AcyclicEmbedding F} (d : ShiftData r TB TG)
    (M : C) :
    TG.map ((F.rightDerived 0).map (r.sc M).g) ≫ (d.e₀ (r.sc M).X₃).inv ≫
      rightDerivedδ F (d.shortExact_T M) 0 = 0 := by
  have h : (F.rightDerived 0).map (TB.map (r.sc M).g) ≫
      rightDerivedδ F (d.shortExact_T M) 0 = 0 := (rightDerivedδ_exact F (d.shortExact_T M) 0).1
  have hn : TG.map ((F.rightDerived 0).map (r.sc M).g) ≫ (d.e₀ (r.sc M).X₃).inv =
      (d.e₀ (r.sc M).X₂).inv ≫ (F.rightDerived 0).map (TB.map (r.sc M).g) := by
    rw [Iso.comp_inv_eq, Category.assoc, d.e₀_nat, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hn, Category.assoc, h, Limits.comp_zero]

private noncomputable def ShiftData.oneIso {r : AcyclicEmbedding F} (d : ShiftData r TB TG)
    (M : C) :
    (F.rightDerived 1).obj (TB.obj M) ≅ TG.obj ((F.rightDerived 1).obj M) :=
  isoOfExactCokernel (rightDerivedδ_exact F (d.shortExact_T M) 0).2.2.1
    (d.exact_TG (rightDerivedδ_exact F (r.shortExact M) 0).2.2.1)
    (d.epi_δT M) (d.epi_TG _ (r.epi_δ M)) (d.e₀ (r.sc M).X₃)
    (d.comp_e₀_comp_δ M) (d.comp_e₀_inv_comp_δT M)

private lemma ShiftData.δT_oneIso_hom {r : AcyclicEmbedding F} (d : ShiftData r TB TG) (M : C) :
    rightDerivedδ F (d.shortExact_T M) 0 ≫ (d.oneIso M).hom =
      (d.e₀ (r.sc M).X₃).hom ≫ TG.map (rightDerivedδ F (r.shortExact M) 0) :=
  isoOfExactCokernel_hom (rightDerivedδ_exact F (d.shortExact_T M) 0).2.2.1
    (d.exact_TG (rightDerivedδ_exact F (r.shortExact M) 0).2.2.1)
    (d.epi_δT M) (d.epi_TG _ (r.epi_δ M)) (d.e₀ (r.sc M).X₃)
    (d.comp_e₀_comp_δ M) (d.comp_e₀_inv_comp_δT M)

private noncomputable def ShiftData.succSuccIso {r : AcyclicEmbedding F} (d : ShiftData r TB TG)
    (M : C) (n : ℕ)
    (ePrev : (F.rightDerived (n + 1)).obj (TB.obj (r.sc M).X₃) ≅
      TG.obj ((F.rightDerived (n + 1)).obj (r.sc M).X₃)) :
    (F.rightDerived (n + 2)).obj (TB.obj M) ≅ TG.obj ((F.rightDerived (n + 2)).obj M) :=
  have : IsIso (rightDerivedδ F (r.shortExact M) (n + 1)) :=
    isIso_rightDerivedδ_of_isZero F (r.shortExact M) n (r.isZero M n) (r.isZero M (n + 1))
  have : IsIso (rightDerivedδ F (d.shortExact_T M) (n + 1)) :=
    isIso_rightDerivedδ_of_isZero F (d.shortExact_T M) n (d.isZero_T M n) (d.isZero_T M (n + 1))
  (asIso (rightDerivedδ F (d.shortExact_T M) (n + 1))).symm ≪≫ ePrev ≪≫
    TG.mapIso (asIso (rightDerivedδ F (r.shortExact M) (n + 1)))

omit [Limits.PreservesFiniteLimits F] in
private lemma ShiftData.δT_succSuccIso_hom {r : AcyclicEmbedding F} (d : ShiftData r TB TG)
    (M : C) (n : ℕ)
    (ePrev : (F.rightDerived (n + 1)).obj (TB.obj (r.sc M).X₃) ≅
      TG.obj ((F.rightDerived (n + 1)).obj (r.sc M).X₃)) :
    rightDerivedδ F (d.shortExact_T M) (n + 1) ≫ (d.succSuccIso M n ePrev).hom =
      ePrev.hom ≫ TG.map (rightDerivedδ F (r.shortExact M) (n + 1)) := by
  have : IsIso (rightDerivedδ F (d.shortExact_T M) (n + 1)) :=
    isIso_rightDerivedδ_of_isZero F (d.shortExact_T M) n (d.isZero_T M n) (d.isZero_T M (n + 1))
  change rightDerivedδ F (d.shortExact_T M) (n + 1) ≫
    inv (rightDerivedδ F (d.shortExact_T M) (n + 1)) ≫ ePrev.hom ≫
      TG.map (rightDerivedδ F (r.shortExact M) (n + 1)) = _
  rw [IsIso.hom_inv_id_assoc]

/-- The dimension-shifted isomorphisms `RⁱF(TB M) ≅ TG(RⁱF M)`. -/
private noncomputable def ShiftData.shiftIso {r : AcyclicEmbedding F} (d : ShiftData r TB TG) :
    (i : ℕ) → (M : C) → ((F.rightDerived i).obj (TB.obj M) ≅ TG.obj ((F.rightDerived i).obj M))
  | 0, M => d.e₀ M
  | 1, M => d.oneIso M
  | n + 2, M => d.succSuccIso M n (d.shiftIso (n + 1) (r.sc M).X₃)

private lemma ShiftData.shiftIso_natural {r : AcyclicEmbedding F} (d : ShiftData r TB TG)
    {TB' : C ⥤ C} {TG' : D ⥤ D} [TB'.PreservesZeroMorphisms]
    [TG'.PreservesZeroMorphisms] (d' : ShiftData r TB' TG') (α : TB ⟶ TB') (β : TG ⟶ TG')
    (h : ∀ M : C, β.app (F.obj M) ≫ d'.t M = d.t M ≫ F.map (α.app M)) (i : ℕ) (M : C) :
    (F.rightDerived i).map (α.app M) ≫ (d'.shiftIso i M).hom =
      (d.shiftIso i M).hom ≫ β.app ((F.rightDerived i).obj M) := by
  induction i generalizing M with
  | zero => exact d.e₀_natural d' α β h M
  | succ k ih =>
    have hnat := rightDerivedδ_naturality F (d.shortExact_T M) (d'.shortExact_T M)
      ((r.sc M).mapNatTrans α) k
    cases k with
    | zero =>
      exact eq_of_epi_δ_square _ (d.epi_δT M) hnat (d'.δT_oneIso_hom M) (d.δT_oneIso_hom M)
        (d.e₀_natural d' α β h (r.sc M).X₃) (β.naturality _).symm
    | succ m =>
      have hIso := isIso_rightDerivedδ_of_isZero F (d.shortExact_T M) m (d.isZero_T M m)
        (d.isZero_T M (m + 1))
      exact eq_of_epi_δ_square _ (@IsIso.epi_of_iso _ _ _ _ _ hIso) hnat
        (d'.δT_succSuccIso_hom M m _) (d.δT_succSuccIso_hom M m _)
        (ih (r.sc M).X₃) (β.naturality _).symm

end DimensionShift

section TensorFunctors

private instance instIsRightAdjoint_indBToGL2 : (indBToGL2 R).IsRightAdjoint :=
  ⟨_, ⟨frobeniusReciprocity R⟩⟩

private noncomputable def tensorBFunctor (V : GL2Mod R) : BMod R ⥤ BMod R where
  obj M := tensorB R ((resB R).obj V) M
  map g := tensorMapB R (𝟙 ((resB R).obj V)) g
  map_id _ := TauCeti.Comodule.Hom.toLinearMap_injective (TensorProduct.ext' fun _ _ ↦ rfl)
  map_comp _ _ := TauCeti.Comodule.Hom.toLinearMap_injective (TensorProduct.ext' fun _ _ ↦ rfl)

private noncomputable def tensorGL2Functor (V : GL2Mod R) : GL2Mod R ⥤ GL2Mod R where
  obj M := tensorGL2 R V M
  map g := tensorMapG R (𝟙 V) g
  map_id _ := TauCeti.Comodule.Hom.toLinearMap_injective (TensorProduct.ext' fun _ _ ↦ rfl)
  map_comp _ _ := TauCeti.Comodule.Hom.toLinearMap_injective (TensorProduct.ext' fun _ _ ↦ rfl)

private instance instAdditive_tensorBFunctor (V : GL2Mod R) : (tensorBFunctor R V).Additive where
  map_add {M N f g} := TauCeti.Comodule.Hom.toLinearMap_injective (TensorProduct.ext' fun x y ↦ by
    change x ⊗ₜ[R] (f y + g y) = x ⊗ₜ[R] f y + x ⊗ₜ[R] g y
    exact TensorProduct.tmul_add x (f y) (g y))

private instance instAdditive_tensorGL2Functor (V : GL2Mod R) :
    (tensorGL2Functor R V).Additive where
  map_add {M N f g} := TauCeti.Comodule.Hom.toLinearMap_injective (TensorProduct.ext' fun x y ↦ by
    change x ⊗ₜ[R] (f y + g y) = x ⊗ₜ[R] f y + x ⊗ₜ[R] g y
    exact TensorProduct.tmul_add x (f y) (g y))

private noncomputable def tensorBNat {V W : GL2Mod R} (f : V ⟶ W) :
    tensorBFunctor R V ⟶ tensorBFunctor R W where
  app M := tensorMapB R ((resB R).map f) (𝟙 M)
  naturality _ _ _ :=
    TauCeti.Comodule.Hom.toLinearMap_injective (TensorProduct.ext' fun _ _ ↦ rfl)

private noncomputable def tensorGL2Nat {V W : GL2Mod R} (f : V ⟶ W) :
    tensorGL2Functor R V ⟶ tensorGL2Functor R W where
  app N := tensorMapG R f (𝟙 N)
  naturality _ _ _ :=
    TauCeti.Comodule.Hom.toLinearMap_injective (TensorProduct.ext' fun _ _ ↦ rfl)

private lemma tensorBFunctor_map_shortExact (V : GL2Mod R) [Module.Flat R V]
    {S : ShortComplex (BMod R)} (hS : S.ShortExact) :
    (S.map (tensorBFunctor R V)).ShortExact := by
  have : Module.Flat R ((resB R).obj V) := ‹Module.Flat R V›
  refine TauCeti.ComoduleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · exact Module.Flat.lTensor_exact ((resB R).obj V)
      (S.comoduleCat_exact_iff_function_exact.1 hS.exact)
  · exact Module.Flat.lTensor_preserves_injective_linearMap _ hS.comoduleCat_injective_f
  · exact LinearMap.lTensor_surjective ((resB R).obj V) hS.comoduleCat_surjective_g

private lemma tensorGL2Functor_map_exact (V : GL2Mod R) [Module.Flat R V]
    {S : ShortComplex (GL2Mod R)} (hS : S.Exact) : (S.map (tensorGL2Functor R V)).Exact :=
  TauCeti.ComoduleCat.shortComplex_exact _
    (Module.Flat.lTensor_exact V (S.comoduleCat_exact_iff_function_exact.1 hS))

private lemma tensorGL2Functor_map_epi (V : GL2Mod R) {M N : GL2Mod R} (g : M ⟶ N) [Epi g] :
    Epi ((tensorGL2Functor R V).map g) := by
  have hsurj : Function.Surjective g :=
    (ModuleCat.epi_iff_surjective _).mp ((forget₂ (GL2Mod R) (ModuleCat.{u} R)).map_epi g)
  exact (forget₂ (GL2Mod R) (ModuleCat.{u} R)).epi_of_epi_map
    ((ModuleCat.epi_iff_surjective _).mpr (LinearMap.lTensor_surjective V hsurj))

private lemma rightDerivedInd_tensor_cofree_isZero (V : GL2Mod R) (N : ModuleCat.{u} R) (n : ℕ) :
    Limits.IsZero ((rightDerivedInd R (n + 1)).obj
      (tensorB R ((resB R).obj V) ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N))) :=
  Limits.IsZero.of_iso
    (rightDerivedInd_cofree_isZero R (ModuleCat.of R (((resB R).obj V) ⊗[R] N)) n)
    ((rightDerivedInd R (n + 1)).mapIso (tensorCofreeIso R ((resB R).obj V) N))

/-- The cofree embeddings `M ↪ M ⊗ 𝒪(B)` are `Ind_B^{GL₂}`-acyclic. -/
private noncomputable def cofreeEmbedding : AcyclicEmbedding (indBToGL2 R) where
  J M := (TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj (ModuleCat.of R M)
  ι M := (TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).unit.app M
  mono_ι M := (forget₂ (BMod R) (ModuleCat.{u} R)).mono_of_mono_map
    ((ModuleCat.mono_iff_injective _).2 (by
      change Function.Injective
        ((TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).unit.app M).toLinearMap
      rw [TauCeti.ComoduleCat.cofreeAdjunction_unit_app_toLinearMap]
      exact TauCeti.Comodule.coact_injective))
  isZero M n := rightDerivedInd_cofree_isZero R (ModuleCat.of R M) n

/-- Dimension-shifting data for `V|_B ⊗ -` and `V ⊗ -` with `V` flat, via the tensor identity. -/
private noncomputable def tensorShiftData (V : GL2Mod R) [Module.Flat R V] :
    ShiftData (cofreeEmbedding R) (tensorBFunctor R V) (tensorGL2Functor R V) where
  isZero_T M n := rightDerivedInd_tensor_cofree_isZero R V (ModuleCat.of R M) n
  shortExact_T M := tensorBFunctor_map_shortExact R V ((cofreeEmbedding R).shortExact M)
  exact_TG hS := tensorGL2Functor_map_exact R V hS
  epi_TG g _ := tensorGL2Functor_map_epi R V g
  t M := tensorIdHom R V M
  isIso_t M := isIso_tensorIdHom R V M
  t_nat g := tensorIdHom_natural_right R V g

end TensorFunctors

/-- **Natural derived tensor identity**: for any `B`-module `M` and `i : ℕ`, there is a natural
isomorphism `Rⁱ Ind_B^{GL₂}(V|_B ⊗ M) ≅ V ⊗ Rⁱ Ind_B^{GL₂}(M)` for all `R`-flat `GL₂`-modules `V`. -/
theorem rightDerivedInd_tensor_identity_natural (M : BMod R) (i : ℕ) :
    ∃ e : ∀ (V : GL2Mod R) [Module.Flat R V],
        (rightDerivedInd R i).obj (tensorB R ((resB R).obj V) M) ≅
          tensorGL2 R V ((rightDerivedInd R i).obj M),
      ∀ {V W : GL2Mod R} [Module.Flat R V] [Module.Flat R W] (f : V ⟶ W),
        (rightDerivedInd R i).map (TauCeti.Comodule.Hom.tensorMap ((resB R).map f) (𝟙 M)) ≫
            (e W).hom =
          (e V).hom ≫ TauCeti.Comodule.Hom.tensorMap f (𝟙 ((rightDerivedInd R i).obj M)) :=
  ⟨fun V _ ↦ (tensorShiftData R V).shiftIso i M, fun {V W} _ _ f ↦
    (tensorShiftData R V).shiftIso_natural (tensorShiftData R W) (tensorBNat R f)
      (tensorGL2Nat R f) (fun N ↦ tensorIdHom_natural_left R f N) i M⟩

end RationalGL2
