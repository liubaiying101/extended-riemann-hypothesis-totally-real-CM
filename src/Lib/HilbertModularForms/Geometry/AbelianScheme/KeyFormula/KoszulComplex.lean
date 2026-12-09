module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.KoszulAbstract
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.KoszulComplexAux
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import Mathlib.Tactic.Lemma

/-!
# Untwisted and Twisted Koszul Complex on a Scheme

For an invertible sheaf `M` on `X` and globally generating sections `s : Fin d → Γ(M.obj, ⊤)`
(`⨆ i, M.obj.nonvanishingLocus (s i) = ⊤`):
1. Untwisted Koszul complex `koszulObj`, `koszulDiff`, `koszulDiff_comp`, `exact_koszulDiff`,
   `epi_koszulDiff_zero`, `mono_koszulDiff_top`.
2. Right-twisted Koszul complex `koszulTwistedObj M d p N := koszulObj M d p ⊗ N.obj` and
   `koszulTwistedDiff M s p N := koszulDiff M s p ▷ N.obj`, preserving exactness via the
   autoequivalence `(InvertibleSheaf.tensorRightDualEquivalence N).inverse`.
3. Identification `koszulTwistedObj M d p (M^{⊗ m}) ≅ ⨁_{I : KIdx d p} M^{⊗ (m - p)}` for `p ≤ m`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-! ### 1. Untwisted Koszul Complex on a Scheme -/

/-- Untwisted Koszul term `K_p := ⨁_{I : KIdx d p} (M⁻¹)^{⊗ p}` on `X`. -/
abbrev koszulObj {X : Scheme.{0}} (M : InvertibleSheaf X) (d p : ℕ) : X.Modules :=
  absKoszulObj (fun k ↦ (TauCeti.tensorPow (InvertibleSheaf.dual M) k).obj) d p

/-- Untwisted Koszul differential `d_p : K_{p+1} ⟶ K_p`. -/
def koszulDiff {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X) (s : Fin d → Γ(M.obj, ⊤))
    (p : ℕ) : koszulObj M d (p + 1) ⟶ koszulObj M d p :=
  absKoszulDiff (fun k ↦ (TauCeti.tensorPow (InvertibleSheaf.dual M) k).obj)
    (koszulContract M s) p

lemma koszulDiff_comp {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X) (s : Fin d → Γ(M.obj, ⊤))
    (p : ℕ) : koszulDiff M s (p + 1) ≫ koszulDiff M s p = 0 :=
  absKoszulDiff_comp (fun k ↦ (TauCeti.tensorPow (InvertibleSheaf.dual M) k).obj)
    (koszulContract M s) (koszulContract_comm M s) p

lemma isZero_koszulObj_of_lt {X : Scheme.{0}} (M : InvertibleSheaf X) {d p : ℕ} (h : d < p) :
    IsZero (koszulObj M d p) := by
  refine (Limits.IsZero.iff_id_eq_zero (X := _)).mpr ?_
  apply biproduct.hom_ext; intro I
  have hle : I.1.card ≤ d := by
    calc I.1.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = d := by simp
  omega

private def pullbackKoszulIso {X U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (M : InvertibleSheaf X) (d p : ℕ) :
    (Scheme.Modules.pullback j).obj (koszulObj M d p) ≅
      absKoszulObj (fun k ↦ (Scheme.Modules.pullback j).obj
        (TauCeti.tensorPow (InvertibleSheaf.dual M) k).obj) d p := by
  have : (Scheme.Modules.pullback j).Additive :=
    (Scheme.Modules.pullback j).additive_of_preserves_binary_products
  exact (Scheme.Modules.pullback j).mapBiproduct
    (fun _ : KIdx d p ↦ (TauCeti.tensorPow (InvertibleSheaf.dual M) p).obj)

private lemma pullbackKoszulIso_naturality {X U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    {d : ℕ} (M : InvertibleSheaf X) (s : Fin d → Γ(M.obj, ⊤)) (p : ℕ) :
    (Scheme.Modules.pullback j).map (koszulDiff M s p) ≫ (pullbackKoszulIso j M d p).hom =
      (pullbackKoszulIso j M d (p + 1)).hom ≫
        absKoszulDiff (fun k ↦ (Scheme.Modules.pullback j).obj
            (TauCeti.tensorPow (InvertibleSheaf.dual M) k).obj)
          (fun k a ↦ (Scheme.Modules.pullback j).map (koszulContract M s k a)) p := by
  let P := Scheme.Modules.pullback j
  have : P.Additive := P.additive_of_preserves_binary_products
  have hι_inv (k : ℕ) (I : KIdx d k) :
      biproduct.ι (fun _ : KIdx d k ↦ P.obj (TauCeti.tensorPow (InvertibleSheaf.dual M) k).obj) I ≫
          (pullbackKoszulIso j M d k).inv =
        P.map (biproduct.ι (fun _ : KIdx d k ↦ (TauCeti.tensorPow (InvertibleSheaf.dual M) k).obj) I) := by
    dsimp only [pullbackKoszulIso, P]
    rw [Functor.mapBiproduct_inv, biproduct.ι_desc]
  have hmap_ι_hom (k : ℕ) (J : KIdx d k) :
      P.map (biproduct.ι (fun _ : KIdx d k ↦ (TauCeti.tensorPow (InvertibleSheaf.dual M) k).obj) J) ≫
          (pullbackKoszulIso j M d k).hom =
        biproduct.ι (fun _ : KIdx d k ↦ P.obj (TauCeti.tensorPow (InvertibleSheaf.dual M) k).obj) J := by
    rw [← hι_inv k J, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Iso.inv_comp_eq]
  apply biproduct.hom_ext'; intro I
  change biproduct.ι _ I ≫ (pullbackKoszulIso j M d (p + 1)).inv ≫ P.map (koszulDiff M s p) ≫
      (pullbackKoszulIso j M d p).hom =
    biproduct.ι _ I ≫ absKoszulDiff (fun k ↦ P.obj (TauCeti.tensorPow (InvertibleSheaf.dual M) k).obj)
      (fun k a ↦ P.map (koszulContract M s k a)) p
  rw [← Category.assoc, hι_inv (p + 1) I, ← Category.assoc (P.map _), ← P.map_comp,
    koszulDiff, absKoszulDiff, biproduct.ι_desc, P.map_sum, Preadditive.sum_comp,
    absKoszulDiff, biproduct.ι_desc]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ I.1
  · rw [dite_eq_left_of_eq_true (eq_true ha), dite_eq_left_of_eq_true (eq_true ha),
      P.map_zsmul, Preadditive.zsmul_comp, P.map_comp, Category.assoc, hmap_ι_hom p]
  · rw [dite_eq_right_of_eq_false (eq_false ha), dite_eq_right_of_eq_false (eq_false ha),
      P.map_zero, zero_comp]

/-- **Exactness of the untwisted Koszul complex** at every degree `p ≥ 0`. -/
theorem exact_koszulDiff {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤))
    (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤) (p : ℕ) :
    (ShortComplex.mk (koszulDiff M s (p + 1)) (koszulDiff M s p) (koszulDiff_comp M s p)).Exact := by
  refine exact_of_iSup_eq_top (fun i : Fin d ↦ M.obj.nonvanishingLocus (s i)) hcov _ fun i₀ ↦ ?_
  let j := (M.obj.nonvanishingLocus (s i₀)).ι
  let F (k : ℕ) := (Scheme.Modules.pullback j).obj (TauCeti.tensorPow (InvertibleSheaf.dual M) k).obj
  let c (k : ℕ) (a : Fin d) := (Scheme.Modules.pullback j).map (koszulContract M s k a)
  have hcomm (k a b) : c (k + 1) a ≫ c k b = c (k + 1) b ≫ c k a := by
    dsimp [c]; rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      koszulContract_comm]
  have hiso (k : ℕ) : IsIso (c k i₀) :=
    isIso_pullback_koszulContract_of_nonvanishingLocus M s k i₀
  let S_abs := ShortComplex.mk (absKoszulDiff F c (p + 1)) (absKoszulDiff F c p)
    (absKoszulDiff_comp F c hcomm p)
  have hEx_abs : S_abs.Exact :=
    exact_of_contracting_homotopy S_abs (absKoszulHtpy F c i₀ hiso (p + 1))
      (absKoszulHtpy F c i₀ hiso p) (absKoszulHtpy_succ_comp_diff_add F c hcomm i₀ hiso p)
  let e : ((ShortComplex.mk (koszulDiff M s (p + 1)) (koszulDiff M s p)
      (koszulDiff_comp M s p)).map (Scheme.Modules.pullback j)) ≅ S_abs :=
    ShortComplex.isoMk (pullbackKoszulIso j M d (p + 2)) (pullbackKoszulIso j M d (p + 1))
      (pullbackKoszulIso j M d p) (pullbackKoszulIso_naturality j M s (p + 1)).symm
      (pullbackKoszulIso_naturality j M s p).symm
  exact ShortComplex.exact_of_iso e.symm hEx_abs

/-- **Right exactness:** `d_0 : K_1 ⟶ K_0` is an epimorphism. -/
theorem epi_koszulDiff_zero {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤))
    (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤) :
    Epi (koszulDiff M s 0) := by
  refine epi_of_iSup_eq_top (fun i : Fin d ↦ M.obj.nonvanishingLocus (s i)) hcov _ fun i₀ ↦ ?_
  let j := (M.obj.nonvanishingLocus (s i₀)).ι
  let F (k : ℕ) := (Scheme.Modules.pullback j).obj (TauCeti.tensorPow (InvertibleSheaf.dual M) k).obj
  let c (k : ℕ) (a : Fin d) := (Scheme.Modules.pullback j).map (koszulContract M s k a)
  have hiso (k : ℕ) : IsIso (c k i₀) :=
    isIso_pullback_koszulContract_of_nonvanishingLocus M s k i₀
  have : Epi (absKoszulDiff F c 0) :=
    epi_of_epi_fac (absKoszulHtpy_zero_comp_diff F c i₀ hiso)
  have hfac : (pullbackKoszulIso j M d 1).hom ≫ absKoszulDiff F c 0 ≫
      (pullbackKoszulIso j M d 0).inv = (Scheme.Modules.pullback j).map (koszulDiff M s 0) := by
    rw [← Category.assoc, ← pullbackKoszulIso_naturality j M s 0, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [← hfac]; exact epi_comp _ _

/-- **Left exactness:** for `d ≥ 1`, `d_{d-1} : K_d ⟶ K_{d-1}` is a monomorphism. -/
theorem mono_koszulDiff_top {X : Scheme.{0}} {d : ℕ} (hd : 1 ≤ d) (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤))
    (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤) :
    Mono (koszulDiff M s (d - 1)) := by
  have hex := exact_koszulDiff M s hcov (d - 1)
  have hz : IsZero (koszulObj M d (d - 1 + 2)) := isZero_koszulObj_of_lt M (by omega)
  have h0 : koszulDiff M s (d - 1 + 1) = 0 := hz.eq_of_src _ _
  exact ShortComplex.Exact.mono_g hex h0

/-! ### 2. Twisted Koszul Complex -/

/-- Right-twisted Koszul term `K_p ⊗ N`. -/
abbrev koszulTwistedObj {X : Scheme.{0}} (M : InvertibleSheaf X) (d p : ℕ)
    (N : InvertibleSheaf X) : X.Modules :=
  (InvertibleSheaf.tensorRightDualEquivalence N).inverse.obj (koszulObj M d p)

/-- Right-twisted Koszul differential `d_p ▷ N : (K_{p+1} ⊗ N) ⟶ (K_p ⊗ N)`. -/
def koszulTwistedDiff {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X) (s : Fin d → Γ(M.obj, ⊤))
    (p : ℕ) (N : InvertibleSheaf X) :
    koszulTwistedObj M d (p + 1) N ⟶ koszulTwistedObj M d p N :=
  (InvertibleSheaf.tensorRightDualEquivalence N).inverse.map (koszulDiff M s p)

lemma koszulTwistedDiff_comp {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤)) (p : ℕ) (N : InvertibleSheaf X) :
    koszulTwistedDiff M s (p + 1) N ≫ koszulTwistedDiff M s p N = 0 := by
  have : (InvertibleSheaf.tensorRightDualEquivalence N).inverse.Additive :=
    (InvertibleSheaf.tensorRightDualEquivalence N).inverse.additive_of_preserves_binary_products
  rw [koszulTwistedDiff, koszulTwistedDiff, ← CategoryTheory.Functor.map_comp, koszulDiff_comp,
    Functor.map_zero]

theorem exact_koszulTwistedDiff {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤))
    (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤) (p : ℕ) (N : InvertibleSheaf X) :
    (ShortComplex.mk (koszulTwistedDiff M s (p + 1) N) (koszulTwistedDiff M s p N)
      (koszulTwistedDiff_comp M s p N)).Exact := by
  have : (InvertibleSheaf.tensorRightDualEquivalence N).inverse.Additive :=
    (InvertibleSheaf.tensorRightDualEquivalence N).inverse.additive_of_preserves_binary_products
  exact (exact_koszulDiff M s hcov p).map (InvertibleSheaf.tensorRightDualEquivalence N).inverse

theorem epi_koszulTwistedDiff_zero {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤))
    (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤) (N : InvertibleSheaf X) :
    Epi (koszulTwistedDiff M s 0 N) := by
  have := epi_koszulDiff_zero M s hcov
  exact (InvertibleSheaf.tensorRightDualEquivalence N).inverse.map_epi (koszulDiff M s 0)

theorem mono_koszulTwistedDiff_top {X : Scheme.{0}} {d : ℕ} (hd : 1 ≤ d) (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤))
    (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤) (N : InvertibleSheaf X) :
    Mono (koszulTwistedDiff M s (d - 1) N) := by
  have := mono_koszulDiff_top hd M s hcov
  exact (InvertibleSheaf.tensorRightDualEquivalence N).inverse.map_mono (koszulDiff M s (d - 1))

/-- Every twisted Koszul term `K_p ⊗ M^{⊗ m}` (`p ≤ m`) is isomorphic to
`⨁_{I : KIdx d p} M^{⊗ (m - p)}`. -/
theorem nonempty_koszulTwistedObj_tensorPow_iso {X : Scheme.{0}} (M : InvertibleSheaf X)
    {d p m : ℕ} (hpm : p ≤ m) :
    Nonempty (koszulTwistedObj M d p (TauCeti.tensorPow M m) ≅
      ⨁ (fun _ : KIdx d p ↦ (TauCeti.tensorPow M (m - p)).obj)) := by
  let E := (InvertibleSheaf.tensorRightDualEquivalence (TauCeti.tensorPow M m)).inverse
  have : E.Additive := E.additive_of_preserves_binary_products
  have hcl : LineBundleClass.mk (TauCeti.tensorPow (InvertibleSheaf.dual M) p ⊗
      TauCeti.tensorPow M m) = LineBundleClass.mk (TauCeti.tensorPow M (m - p)) := by
    rw [LineBundleClass.mk_tensorObj, LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow,
      LineBundleClass.mk_tensorPow, ← LineBundleClass.inv_mk, inv_pow]
    have hm : m = p + (m - p) := (Nat.add_sub_of_le hpm).symm
    conv_lhs => rhs; rw [hm]
    rw [pow_add, inv_mul_cancel_left]
  obtain ⟨eTerm⟩ := LineBundleClass.mk_eq_mk_iff.mp hcl
  have heObj : E.obj (TauCeti.tensorPow (InvertibleSheaf.dual M) p).obj =
      (TauCeti.tensorPow (InvertibleSheaf.dual M) p ⊗ TauCeti.tensorPow M m).obj := by
    dsimp only [E]
    rw [InvertibleSheaf.tensorRightDualEquivalence_inverse]
    rfl
  exact ⟨E.mapBiproduct (fun _ : KIdx d p ↦ (TauCeti.tensorPow (InvertibleSheaf.dual M) p).obj) ≪≫
    biproduct.mapIso fun _ ↦ eqToIso heObj ≪≫ eTerm⟩

/-- `koszulTwistedObj M d p N` is always quasicoherent. -/
instance isQuasicoherent_koszulTwistedObj {X : Scheme.{0}} (M : InvertibleSheaf X) (d p : ℕ)
    (N : InvertibleSheaf X) : (koszulTwistedObj M d p N).IsQuasicoherent := by
  let E := (InvertibleSheaf.tensorRightDualEquivalence N).inverse
  have : E.Additive := E.additive_of_preserves_binary_products
  have heObj : E.obj (TauCeti.tensorPow (InvertibleSheaf.dual M) p).obj =
      (TauCeti.tensorPow (InvertibleSheaf.dual M) p ⊗ N).obj := by
    dsimp only [E]
    rw [InvertibleSheaf.tensorRightDualEquivalence_inverse]
    rfl
  let e : koszulTwistedObj M d p N ≅
      ⨁ (fun _ : KIdx d p ↦ (TauCeti.tensorPow (InvertibleSheaf.dual M) p ⊗ N).obj) :=
    E.mapBiproduct (fun _ : KIdx d p ↦ (TauCeti.tensorPow (InvertibleSheaf.dual M) p).obj) ≪≫
      biproduct.mapIso fun _ ↦ eqToIso heObj
  let fam : KIdx d p → FiniteLocallyFreeSheaf X := fun _ ↦
    (InvertibleSheaf.toFiniteLocallyFree X).obj (TauCeti.tensorPow (InvertibleSheaf.dual M) p ⊗ N)
  let Q : FiniteLocallyFreeSheaf X := ⨁ fam
  let eQ : koszulTwistedObj M d p N ≅ Q.obj :=
    e ≪≫ ((ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X)).mapBiproduct fam).symm
  let F : FiniteLocallyFreeSheaf X :=
    ⟨koszulTwistedObj M d p N, (Scheme.Modules.isFiniteLocallyFree X).prop_of_iso eQ.symm Q.property⟩
  let G : SheafOfModules X.ringCatSheaf := F.obj
  have : G.IsLocallyFree := F.property.1
  exact inferInstanceAs G.IsQuasicoherent

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
