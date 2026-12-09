module

public import Lib.General.Geometry.ProjectiveSpace
public import Mathlib.RingTheory.Valuation.ValuationRing
import Lib.HilbertModularForms.Geometry.Engine.RMCuspCharSubscheme
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Augmented Cusp Character Locus in `ProjSpace (T ⊕ Unit) ⨯ Spec O`
Defines `augStarHomogIdeal`, `rmAugStarClosed`, `augCuspCharClosed`, `rmAugCuspCharLocus`,
closedness, chart containment, coordinate landing criteria, and finiteness over `Spec O`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial New New.ProjSpace
open scoped Pointwise

namespace Lib.HilbertModularForms.Geometry.Engine
attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev AugS (O T : Type) [CommRing O] : Scheme.{0} := ProjSpace (T ⊕ Unit) ⨯ Spec (.of O)
private abbrev AugB (T : Type) := ProjSpace.hyperplaneBundle (T ⊕ Unit)
private lemma mul_pow_mem {T : Type} (k₁ k₂ : T ⊕ Unit) (m : ℕ) :
    (MvPolynomial.X k₁ * MvPolynomial.X k₂ : MvPolynomial (T ⊕ Unit) ℤ) ^ m ∈
      MvPolynomial.homogeneousSubmodule.{0} (T ⊕ Unit) ℤ (2 * m) := by
  simpa [smul_eq_mul, mul_comm] using SetLike.pow_mem_graded m (SetLike.mul_mem_graded
    (ProjSpace.X_mem_homogeneousSubmodule k₁) (ProjSpace.X_mem_homogeneousSubmodule k₂))
private lemma pow_sub_pow_mem_asHomogeneousIdeal_iff {K : Type} [Field K] {ι : Type} {a : ι}
    {t : Spec (.of K) ⟶ ProjSpace ι} (ht : LandsIn t ((ProjSpace.hyperplaneBundle ι).opens a)) (k₁ k₂ : ι) (m : ℕ) :
    MvPolynomial.X k₁ ^ m - MvPolynomial.X k₂ ^ m ∈ (t (IsLocalRing.closedPoint K)).asHomogeneousIdeal ↔
      (ProjSpace.hyperplaneBundle ι).transition a k₁ (.of K) t ^ m -
        (ProjSpace.hyperplaneBundle ι).transition a k₂ (.of K) t ^ m = 0 := by
  have ha_nmem : (MvPolynomial.X a : MvPolynomial ι ℤ) ∉ (t (IsLocalRing.closedPoint K)).asHomogeneousIdeal := by
    simpa [ProjSpace.hyperplaneBundle, ProjectiveSpectrum.mem_basicOpen] using landsIn_iff_mem.1 ht
  have hp := (t (IsLocalRing.closedPoint K)).isPrime
  have h_iff : MvPolynomial.X k₁ ^ m - MvPolynomial.X k₂ ^ m ∈ (t (IsLocalRing.closedPoint K)).asHomogeneousIdeal ↔
      (MvPolynomial.X a * MvPolynomial.X k₁) ^ m - (MvPolynomial.X a * MvPolynomial.X k₂) ^ m ∈ (t (IsLocalRing.closedPoint K)).asHomogeneousIdeal := by
    rw [show (MvPolynomial.X a * MvPolynomial.X k₁ : MvPolynomial ι ℤ) ^ m - (MvPolynomial.X a * MvPolynomial.X k₂) ^ m =
        MvPolynomial.X a ^ m * (MvPolynomial.X k₁ ^ m - MvPolynomial.X k₂ ^ m) by ring]
    exact ⟨fun h ↦ (t (IsLocalRing.closedPoint K)).asHomogeneousIdeal.toIdeal.mul_mem_left _ h, fun h ↦ (hp.mem_or_mem h).resolve_left fun hpow ↦
      (eq_or_ne m 0).elim (fun hm ↦ hp.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa [hm] using hpow))) (fun _ ↦ ha_nmem (hp.mem_of_pow_mem m hpow))⟩
  rw [h_iff, pow_binomial_mem_asHomogeneousIdeal_iff ht a k₁ k₂ m, (ProjSpace.hyperplaneBundle ι).transition_self a (.of K) t ht, one_mul, one_mul]
private lemma isProper_of_comp_snd {O : Type} [CommRing O] {T : Type} [Finite T]
    {Z : Scheme.{0}} (ι : Z ⟶ AugS O T) (_ : IsProper (ι ≫ prod.snd)) : IsProper ι :=
  have : IsProper (prod.snd : AugS O T ⟶ Spec (.of O)) := isProjEmbedding_projSpace.isProper; .of_comp ι prod.snd
private lemma image_mem_of_coords {O R : Type} [CommRing O] [CommRing R] {T : Type} [Finite T]
    {v : T ⊕ Unit → R} {i : T ⊕ Unit} (hi : IsUnit (v i)) {ι : Spec (.of R) ⟶ AugS O T}
    (hι : ((AugB T).pull prod.fst).IsHomogeneousCoords ι v) (S : Set (AugS O T))
    (hS : ∀ {K : Type} [Field K] (t : Spec (.of K) ⟶ AugS O T) (φ : CommRingCat.of R ⟶ .of K),
      ((AugB T).pull prod.fst).IsHomogeneousCoords t (φ ∘ v) → t (IsLocalRing.closedPoint K) ∈ S) (x : Spec (.of R)) : ι x ∈ S := by
  let K : Type := IsLocalRing.ResidueField ((Spec (.of R)).presheaf.stalk x)
  let p : Spec (.of K) ⟶ Spec (.of R) := (Spec (.of R)).fromSpecResidueField x
  have hmap := hι.map (i := i) isProjEmbedding_projSpace.isLinearSystem hi (Spec.preimage p)
  rw [Spec.map_preimage p] at hmap; rw [← Scheme.fromSpecResidueField_apply x _]; exact hS (p ≫ ι) (Spec.preimage p) hmap
private lemma mem_range_of_coords_lift {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    {T : Type} [Finite T] {v : T ⊕ Unit → R} {i : T ⊕ Unit} (hi : IsUnit (v i))
    {ι : Spec (.of R) ⟶ AugS O T} (hι_snd : ι ≫ prod.snd = Spec.map (CommRingCat.ofHom (algebraMap O R)))
    (hι_coords : ((AugB T).pull prod.fst).IsHomogeneousCoords ι v) {z : AugS O T}
    (hz_in : (prod.fst : AugS O T ⟶ _) z ∈ (AugB T).opens i)
    (h_lift : ∀ {K : Type} [Field K] (pz : Spec (.of K) ⟶ AugS O T) (_ : LandsIn (pz ≫ prod.fst) ((AugB T).opens i))
      (_ : (pz ≫ prod.fst) (IsLocalRing.closedPoint K) = (prod.fst : AugS O T ⟶ _) z),
      ∃ φ : CommRingCat.of R ⟶ .of K, CommRingCat.ofHom (algebraMap O R) ≫ φ = Spec.preimage (pz ≫ prod.snd) ∧
        φ ∘ v = fun j ↦ (AugB T).transition i j (.of K) (pz ≫ prod.fst)) : z ∈ Set.range ι := by
  let K : Type := IsLocalRing.ResidueField ((AugS O T).presheaf.stalk z)
  let pz : Spec (.of K) ⟶ AugS O T := (AugS O T).fromSpecResidueField z
  have hpz : pz (IsLocalRing.closedPoint K) = z := Scheme.fromSpecResidueField_apply z _
  have hfz : (pz ≫ prod.fst) (IsLocalRing.closedPoint K) = (prod.fst : AugS O T ⟶ _) z := congrArg _ hpz
  have ha_in : LandsIn (pz ≫ prod.fst) ((AugB T).opens i) := by rw [landsIn_iff_mem, hfz]; exact hz_in
  obtain ⟨φ, hφ_base, hφ_eq⟩ := h_lift pz ha_in hfz; let q : Spec (.of K) ⟶ Spec (.of R) := Spec.map φ
  have hq_coords : ((AugB T).pull prod.fst).IsHomogeneousCoords (q ≫ ι) (fun j ↦ (AugB T).transition i j (.of K) (pz ≫ prod.fst)) := by
    have h_map := hι_coords.map (i := i) isProjEmbedding_projSpace.isLinearSystem hi φ; rwa [hφ_eq] at h_map
  have hw_unit : IsUnit ((AugB T).transition i i (.of K) (pz ≫ prod.fst)) := by
    change IsUnit ((fun j ↦ (AugB T).transition i j (.of K) (pz ≫ prod.fst)) i); rw [← hφ_eq]; exact hi.map φ.hom
  have hq_eq : q ≫ ι = pz := isProjEmbedding_projSpace.eq_of_isHomogeneousCoords
    (by rw [Category.assoc, hι_snd, ← Spec.map_comp, hφ_base, Spec.map_preimage]) hq_coords
    (LineBundle.IsHomogeneousCoords.pull_iff.2 (ProjSpace.isLinearSystem_hyperplaneBundle.isHomogeneousCoords_transition ha_in))
    ⟨i, (hq_coords.landsIn_iff_isUnit i).2 hw_unit⟩
  let x₀ : Spec (.of K) := IsLocalRing.closedPoint K; exact ⟨q x₀, by rw [← Scheme.Hom.comp_apply, hq_eq, hpz]⟩
private lemma finite_fiber_of_range_eq {O : Type} [CommRing O] {T : Type} {S : Set (AugS O T)}
    {Z : Scheme.{0}} {ι : Z ⟶ AugS O T} (hι_fin : IsFinite (ι ≫ prod.snd))
    (hι_rng : Set.range ι = S) (s : Spec (.of O)) : (S ∩ (prod.snd : AugS O T ⟶ _) ⁻¹' {s}).Finite :=
  ((ι ≫ prod.snd).finite_preimage_singleton s).image ι |>.subset fun _ ⟨hy_S, hy_s⟩ ↦
    let ⟨x, hx⟩ := hι_rng.symm.subset hy_S; ⟨x, by simpa [Scheme.Hom.comp_apply, hx] using hy_s, hx⟩

/-! ### 1. The odd-cusp star point `∗ = [0 : ... : 0 : 1]` -/

/-- Homogeneous ideal in `ℤ[X_i : i ∈ T ⊕ Unit]` generated by `{X_{inl k} | k : T}`. -/
def augStarHomogIdeal (T : Type) : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule.{0} (T ⊕ Unit) ℤ) :=
  ⟨Ideal.span {MvPolynomial.X (Sum.inl k) | k : T}, by
    change Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule.{0} (T ⊕ Unit) ℤ) _; rw [Ideal.IsHomogeneous.iff_exists]
    exact ⟨Subtype.val ⁻¹' {MvPolynomial.X (Sum.inl k) | k : T}, congrArg Ideal.span <| Set.ext fun _ ↦
      ⟨fun ⟨k, hk⟩ ↦ ⟨⟨MvPolynomial.X (Sum.inl k), ⟨1, ProjSpace.X_mem_homogeneousSubmodule _⟩⟩, ⟨k, rfl⟩, hk⟩, fun ⟨_, hq, hqp⟩ ↦ hqp ▸ hq⟩⟩⟩

/-- Closed star-point locus `∗ = [0 : ... : 0 : 1]` in `ProjSpace (T ⊕ Unit) ⨯ Spec O`. -/
def rmAugStarClosed (O : Type) [CommRing O] (T : Type) :
    Set (ProjSpace (T ⊕ Unit) ⨯ Spec (CommRingCat.of O) : Scheme.{0}) :=
  (prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit)) ⁻¹'
    ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule.{0} (T ⊕ Unit) ℤ)
      (augStarHomogIdeal T : Set (MvPolynomial (T ⊕ Unit) ℤ))

theorem isClosed_rmAugStarClosed (O : Type) [CommRing O] (T : Type) : IsClosed (rmAugStarClosed O T) :=
  (ProjectiveSpectrum.isClosed_zeroLocus _ _).preimage (prod.fst : AugS O T ⟶ ProjSpace (T ⊕ Unit)).continuous

theorem coords_landsIn_rmAugStarClosed {O K : Type} [CommRing O] [Field K] {T : Type} {v : T ⊕ Unit → K}
    (t : Spec (.of K) ⟶ ProjSpace (T ⊕ Unit) ⨯ Spec (.of O))
    (ht : ((ProjSpace.hyperplaneBundle (T ⊕ Unit)).pull prod.fst).IsHomogeneousCoords t v)
    (hv0 : ∀ k : T, v (Sum.inl k) = 0) (hv1 : v (Sum.inr ()) ≠ 0) : t (IsLocalRing.closedPoint K) ∈ rmAugStarClosed O T := by
  have ht_fst := LineBundle.IsHomogeneousCoords.pull_iff.1 ht
  have h1_in := (ht_fst.landsIn_iff_isUnit (Sum.inr ())).2 hv1.isUnit
  change Ideal.span _ ≤ _; rw [Ideal.span_le]; rintro _ ⟨k, rfl⟩
  change MvPolynomial.X (Sum.inl k) ∈ ((t ≫ prod.fst) (IsLocalRing.closedPoint K)).asHomogeneousIdeal
  rw [X_mem_asHomogeneousIdeal_iff h1_in (Sum.inl k), ht_fst.transition_eq_mul_inverse hv1.isUnit (Sum.inl k), hv0 k, zero_mul]

theorem mem_rmAugStarClosed_not_mem_chart_inl {O : Type} [CommRing O] {T : Type}
    {x : (ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) : Scheme.{0})} (hx : x ∈ rmAugStarClosed O T) (k : T) :
    (prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ _) x ∉ (ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inl k) :=
  fun h_mem ↦ h_mem (hx (Ideal.subset_span ⟨k, rfl⟩))

theorem exists_finite_closedImmersion_rmAugStar (O : Type) [CommRing O] (T : Type) [Finite T] :
    ∃ ι : Spec (CommRingCat.of O) ⟶ ProjSpace (T ⊕ Unit) ⨯ Spec (CommRingCat.of O),
      IsClosedImmersion ι ∧ IsFinite (ι ≫ prod.snd) ∧ Set.range ι = rmAugStarClosed O T := by
  let v : T ⊕ Unit → O := fun x ↦ match x with | Sum.inl _ => 0 | Sum.inr () => 1
  have hv1 : IsUnit (v (Sum.inr ())) := isUnit_one
  obtain ⟨ι, hι_snd, hι_coords⟩ := ProjSpace.exists_isHomogeneousCoords (𝟙 (Spec (.of O))) hv1
  refine ⟨ι, (IsClosedImmersion.iff_isProper_and_mono ι).2 ⟨isProper_of_comp_snd ι (by rw [hι_snd]; infer_instance),
    @mono_of_mono _ _ _ _ _ ι prod.snd (by rw [hι_snd]; infer_instance)⟩,
    by rw [hι_snd]; infer_instance, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩; exact image_mem_of_coords hv1 hι_coords (rmAugStarClosed O T)
      (fun t _ ht ↦ coords_landsIn_rmAugStarClosed t ht (fun k ↦ by simp [v]) (by simp [v])) x
  · intro z hz
    have hz_in : (prod.fst : AugS O T ⟶ _) z ∈ (AugB T).opens (Sum.inr ()) := by
      obtain ⟨j, hj⟩ := (AugB T).isOpenCover.exists_mem ((prod.fst : AugS O T ⟶ _) z)
      rcases j with k | ⟨⟩; exacts [False.elim (mem_rmAugStarClosed_not_mem_chart_inl hz k hj), hj]
    refine mem_range_of_coords_lift hv1 (by simp [hι_snd]) hι_coords hz_in fun pz h1_in hfz ↦
      ⟨Spec.preimage (pz ≫ prod.snd), by simp, funext fun j ↦ ?_⟩
    rcases j with k | ⟨⟩
    · simp [v, (X_mem_asHomogeneousIdeal_iff h1_in (Sum.inl k)).1 (hfz ▸ hz (Ideal.subset_span ⟨k, rfl⟩))]
    · simp [v, (AugB T).transition_self _ _ _ h1_in]

/-! ### 2. The even-cusp augmented locus `augCuspCharClosed O H a m m'` -/

/-- Homogeneous generators of the augmented power-`(m, m')` cusp-character ideal for `(H, a)`. -/
def augCuspCharGenSet {T : Type} [AddCommGroup T] (H : AddSubgroup T) (a : T) (m m' : ℕ) :
    Set (MvPolynomial (T ⊕ Unit) ℤ) :=
  {p | ∃ k : T, k ∉ a +ᵥ (H : Set T) ∧ p = MvPolynomial.X (Sum.inl k)} ∪
  {p | ∃ h₁ h₂ : H, p = (MvPolynomial.X (Sum.inl (a + h₁.1)) * MvPolynomial.X (Sum.inl (a + h₂.1))) ^ m -
    (MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inl (a + (h₁.1 + h₂.1)))) ^ m} ∪
  {MvPolynomial.X (Sum.inr ()) ^ m' - MvPolynomial.X (Sum.inl 0) ^ m'}

/-- Homogeneous ideal in `ℤ[X_i : i ∈ T ⊕ Unit]` cutting out `augCuspCharClosed O H a m m'`. -/
def augCuspCharHomogIdeal {T : Type} [AddCommGroup T] (H : AddSubgroup T) (a : T) (m m' : ℕ) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule.{0} (T ⊕ Unit) ℤ) :=
  ⟨Ideal.span (augCuspCharGenSet H a m m'), by
    change Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule.{0} (T ⊕ Unit) ℤ) _; rw [Ideal.IsHomogeneous.iff_exists]
    refine ⟨Subtype.val ⁻¹' augCuspCharGenSet H a m m', congrArg Ideal.span <| Set.ext fun _ ↦ ⟨fun hp ↦ ?_, fun ⟨_, hq, hqp⟩ ↦ hqp ▸ hq⟩⟩
    rcases hp with (⟨k, hk, rfl⟩ | ⟨h₁, h₂, rfl⟩) | rfl
    · exact ⟨⟨MvPolynomial.X (Sum.inl k), ⟨1, ProjSpace.X_mem_homogeneousSubmodule _⟩⟩, Or.inl (Or.inl ⟨k, hk, rfl⟩), rfl⟩
    · exact ⟨⟨_, ⟨2 * m, sub_mem (mul_pow_mem _ _ m) (mul_pow_mem _ _ m)⟩⟩, Or.inl (Or.inr ⟨h₁, h₂, rfl⟩), rfl⟩
    · exact ⟨⟨_, ⟨m', sub_mem (by simpa [smul_eq_mul] using SetLike.pow_mem_graded m' (ProjSpace.X_mem_homogeneousSubmodule (Sum.inr ())))
        (by simpa [smul_eq_mul] using SetLike.pow_mem_graded m' (ProjSpace.X_mem_homogeneousSubmodule (Sum.inl (0 : T))))⟩⟩, Or.inr rfl, rfl⟩⟩

/-- Closed subset of `ProjSpace (T ⊕ Unit) ⨯ Spec O` cut out by `augCuspCharHomogIdeal H a m m'`. -/
def augCuspCharClosed (O : Type) [CommRing O] {T : Type} [AddCommGroup T] (H : AddSubgroup T) (a : T) (m m' : ℕ) :
    Set (ProjSpace (T ⊕ Unit) ⨯ Spec (CommRingCat.of O) : Scheme.{0}) :=
  (prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit)) ⁻¹'
    ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule.{0} (T ⊕ Unit) ℤ)
      (augCuspCharHomogIdeal H a m m' : Set (MvPolynomial (T ⊕ Unit) ℤ))

/-- Augmented cusp candidate locus in `ProjSpace (T ⊕ Unit) ⨯ Spec O`. -/
def rmAugCuspCharLocus (O : Type) [CommRing O] (T : Type) [AddCommGroup T] [Fintype T] :
    Set (ProjSpace (T ⊕ Unit) ⨯ Spec (CommRingCat.of O) : Scheme.{0}) :=
  rmAugStarClosed O T ∪ ⋃ (H : AddSubgroup T) (_ : H ≠ ⊤) (a : T), augCuspCharClosed O H a (2 * Fintype.card T) (8 * Fintype.card T)

theorem isClosed_augCuspCharClosed (O : Type) [CommRing O] {T : Type} [AddCommGroup T]
    (H : AddSubgroup T) (a : T) (m m' : ℕ) : IsClosed (augCuspCharClosed O H a m m') :=
  (ProjectiveSpectrum.isClosed_zeroLocus _ _).preimage (prod.fst : AugS O T ⟶ ProjSpace (T ⊕ Unit)).continuous

theorem isClosed_rmAugCuspCharLocus (O : Type) [CommRing O] (T : Type) [AddCommGroup T] [Fintype T] :
    IsClosed (rmAugCuspCharLocus O T) :=
  have : Finite (AddSubgroup T) := Finite.of_injective _ SetLike.coe_injective
  (isClosed_rmAugStarClosed O T).union <| isClosed_iUnion_of_finite fun H ↦ isClosed_iUnion_of_finite fun _ ↦
    isClosed_iUnion_of_finite fun a ↦ isClosed_augCuspCharClosed O H a (2 * Fintype.card T) (8 * Fintype.card T)

theorem augCuspCharClosed_not_mem_chart_inl_of_notMem {O : Type} [CommRing O] {T : Type} [AddCommGroup T]
    {H : AddSubgroup T} {a : T} {m m' : ℕ} {x : (ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) : Scheme.{0})}
    (hx : x ∈ augCuspCharClosed O H a m m') {k : T} (hk : k ∉ a +ᵥ (H : Set T)) :
    (prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit)) x ∉ (ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inl k) :=
  fun h_mem ↦ h_mem (hx (Ideal.subset_span (Or.inl (Or.inl ⟨k, hk, rfl⟩))))

theorem coords_landsIn_augCuspCharClosed {O K : Type} [CommRing O] [Field K] {T : Type} [AddCommGroup T]
    {H : AddSubgroup T} {a : T} {m m' : ℕ} {v : T ⊕ Unit → K} (t : Spec (.of K) ⟶ ProjSpace (T ⊕ Unit) ⨯ Spec (.of O))
    (ht : ((ProjSpace.hyperplaneBundle (T ⊕ Unit)).pull prod.fst).IsHomogeneousCoords t v)
    (hva : v (Sum.inl a) = 1) (hv0 : ∀ {k : T}, k ∉ a +ᵥ (H : Set T) → v (Sum.inl k) = 0)
    (hvm : ∀ h₁ h₂ : H, (v (Sum.inl (a + h₁.1)) * v (Sum.inl (a + h₂.1))) ^ m = (v (Sum.inl a) * v (Sum.inl (a + (h₁.1 + h₂.1)))) ^ m)
    (hvm' : v (Sum.inr ()) ^ m' = v (Sum.inl 0) ^ m') : t (IsLocalRing.closedPoint K) ∈ augCuspCharClosed O H a m m' := by
  have ht_fst := LineBundle.IsHomogeneousCoords.pull_iff.1 ht
  have ha_in := (ht_fst.landsIn_iff_isUnit (Sum.inl a)).2 (hva ▸ isUnit_one)
  have h_tr (j : T ⊕ Unit) : (AugB T).transition (Sum.inl a) j (.of K) (t ≫ prod.fst) = v j := by
    rw [ht_fst.transition_eq_mul_inverse (hva ▸ isUnit_one) j, hva]; simp
  change Ideal.span _ ≤ _; rw [Ideal.span_le]; intro q hq; change q ∈ ((t ≫ prod.fst) (IsLocalRing.closedPoint K)).asHomogeneousIdeal
  rcases hq with (⟨k, hk, rfl⟩ | ⟨h₁, h₂, rfl⟩) | rfl
  · rw [X_mem_asHomogeneousIdeal_iff ha_in (Sum.inl k), h_tr (Sum.inl k)]; exact hv0 hk
  · rw [pow_binomial_mem_asHomogeneousIdeal_iff ha_in, h_tr, h_tr, h_tr, h_tr, sub_eq_zero]; exact hvm h₁ h₂
  · rw [pow_sub_pow_mem_asHomogeneousIdeal_iff ha_in, h_tr, h_tr, sub_eq_zero]; exact hvm'

theorem augCuspCharClosed_subset_chart_a (O : Type) [CommRing O] {T : Type} [AddCommGroup T]
    (H : AddSubgroup T) (a : T) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') :
    augCuspCharClosed O H a m m' ⊆ (prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ ProjSpace (T ⊕ Unit)) ⁻¹'
      ((ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inl a) : Set (ProjSpace (T ⊕ Unit))) := by
  let fst : AugS O T ⟶ ProjSpace (T ⊕ Unit) := prod.fst; intro x hx h_not
  let I := (fst x).asHomogeneousIdeal.toIdeal
  have ha : MvPolynomial.X (Sum.inl a) ∈ I := by simpa [ProjSpace.hyperplaneBundle, ProjectiveSpectrum.mem_basicOpen, I] using h_not
  have hk_ex : ∃ k : T, fst x ∈ (AugB T).opens (Sum.inl k) := by
    obtain ⟨j, hj⟩ := (AugB T).isOpenCover.exists_mem (fst x)
    rcases j with k | ⟨⟩
    · exact ⟨k, hj⟩
    · refine ⟨0, fun h0 ↦ hj <| (fst x).isPrime.mem_of_pow_mem m' ?_⟩
      simpa [I] using I.add_mem (hx (Ideal.subset_span (Or.inr rfl))) (I.pow_mem_of_mem h0 m' hm')
  obtain ⟨k, hk⟩ := hk_ex; obtain ⟨h, hh, rfl⟩ : k ∈ a +ᵥ (H : Set T) := by_contra fun hn ↦ augCuspCharClosed_not_mem_chart_inl_of_notMem hx hn hk
  have h_gen : (MvPolynomial.X (Sum.inl (a +ᵥ h)) * MvPolynomial.X (Sum.inl (a +ᵥ h))) ^ m -
      (MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inl (a + (h + h)))) ^ m ∈ (augCuspCharHomogIdeal H a m m' : Set (MvPolynomial (T ⊕ Unit) ℤ)) := by
    change _ ∈ Ideal.span (augCuspCharGenSet H a m m'); simpa [vadd_eq_add, add_comm] using Ideal.subset_span (Or.inl (Or.inr ⟨⟨h, hh⟩, ⟨h, hh⟩, rfl⟩))
  exact hk (((fst x).isPrime.mem_or_mem ((fst x).isPrime.mem_of_pow_mem m (by
    simpa [I] using I.add_mem (hx h_gen) (I.pow_mem_of_mem (I.mul_mem_right (MvPolynomial.X (Sum.inl (a + (h + h)))) ha) m hm)))).elim id id)

/-! ### 3. Finiteness over `Spec O` -/

/-- Ideal in `O[X_i : i ∈ H ⊕ Unit]` cutting out the affine chart `D₊(X_{inl a})`. -/
def augCuspCharPowIdeal (O : Type) [CommRing O] {T : Type} [AddCommGroup T] (H : AddSubgroup T) (a : T) (m m' : ℕ) :
    Ideal (MvPolynomial (H ⊕ Unit) O) :=
  open Classical in Ideal.span ({MvPolynomial.X (Sum.inl (0 : H)) - 1} ∪
    {p | ∃ h₁ h₂ : H, p = (MvPolynomial.X (Sum.inl h₁) * MvPolynomial.X (Sum.inl h₂)) ^ m - MvPolynomial.X (Sum.inl (h₁ + h₂)) ^ m} ∪
    {MvPolynomial.X (Sum.inr ()) ^ m' - (if h0 : (0 : T) - a ∈ H then MvPolynomial.X (Sum.inl ⟨(0 : T) - a, h0⟩) else 0) ^ m'})

/-- Coordinate ring of the affine chart of `augCuspCharClosed O H a m m'`. -/
abbrev augCuspCharPowRing (O : Type) [CommRing O] {T : Type} [AddCommGroup T] (H : AddSubgroup T) (a : T) (m m' : ℕ) : Type :=
  MvPolynomial (H ⊕ Unit) O ⧸ augCuspCharPowIdeal O H a m m'

private abbrev augMk (O : Type) [CommRing O] {T : Type} [AddCommGroup T] (H : AddSubgroup T) (a : T) (m m' : ℕ) :=
  Ideal.Quotient.mk (augCuspCharPowIdeal O H a m m')

section ChartCoords
variable {O : Type} [CommRing O] {T : Type} [AddCommGroup T] {H : AddSubgroup T} {a : T} {m m' : ℕ}
private lemma aug_chart_coord_zero : augMk O H a m m' (MvPolynomial.X (Sum.inl (0 : H))) = 1 := by
  have h : MvPolynomial.X (Sum.inl (0 : H)) - 1 ∈ augCuspCharPowIdeal O H a m m' := Ideal.subset_span (Or.inl (Or.inl rfl)); simpa using Ideal.Quotient.eq.mpr h
private lemma aug_chart_coord_mul_pow (h₁ h₂ : H) :
    (augMk O H a m m' (MvPolynomial.X (Sum.inl h₁)) * augMk O H a m m' (MvPolynomial.X (Sum.inl h₂))) ^ m =
      augMk O H a m m' (MvPolynomial.X (Sum.inl (h₁ + h₂))) ^ m := by
  have h : (MvPolynomial.X (Sum.inl h₁) * MvPolynomial.X (Sum.inl h₂)) ^ m - MvPolynomial.X (Sum.inl (h₁ + h₂)) ^ m ∈
      augCuspCharPowIdeal O H a m m' := Ideal.subset_span (Or.inl (Or.inr ⟨h₁, h₂, rfl⟩)); simpa [map_pow, map_mul] using Ideal.Quotient.eq.mpr h
private lemma aug_chart_coord_pow_eq_one [Fintype T] (h : H) : augMk O H a m m' (MvPolynomial.X (Sum.inl h)) ^ (m * Fintype.card T) = 1 := by
  let y : H → augCuspCharPowRing O H a m m' := fun x ↦ augMk O H a m m' (MvPolynomial.X (Sum.inl x))
  have h_ind (k : ℕ) : (y h ^ m) ^ k = y (k • h) ^ m := by
    induction k with | zero => simp [y, aug_chart_coord_zero] | succ k ih => rw [pow_succ, ih, ← mul_pow, aug_chart_coord_mul_pow, succ_nsmul]
  change y h ^ (m * Fintype.card T) = 1
  rw [pow_mul, h_ind (Fintype.card T), show Fintype.card T • h = 0 from by ext; simp [card_nsmul_eq_zero], show y 0 = 1 from aug_chart_coord_zero, one_pow]
private lemma aug_chart_coord_inr_pow : open Classical in augMk O H a m m' (MvPolynomial.X (Sum.inr ())) ^ m' =
    (if h0 : (0 : T) - a ∈ H then augMk O H a m m' (MvPolynomial.X (Sum.inl ⟨(0 : T) - a, h0⟩)) else 0) ^ m' := by
  classical
  have h : MvPolynomial.X (Sum.inr ()) ^ m' - (if h0 : (0 : T) - a ∈ H then MvPolynomial.X (Sum.inl ⟨(0 : T) - a, h0⟩) else 0) ^ m' ∈
      augCuspCharPowIdeal O H a m m' := Ideal.subset_span (Or.inr rfl); have heq := Ideal.Quotient.eq.mpr h
  by_cases h0 : (0 : T) - a ∈ H
  · rw [dite_eq_left h0] at heq ⊢; simpa [map_pow] using heq
  · rw [dite_eq_right h0] at heq ⊢; simpa [map_pow] using heq
end ChartCoords

theorem moduleFinite_augCuspCharPowRing (O : Type) [CommRing O] {T : Type} [AddCommGroup T] [Fintype T]
    (H : AddSubgroup T) (a : T) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') : Module.Finite O (augCuspCharPowRing O H a m m') := by
  classical
  let s : Set (augCuspCharPowRing O H a m m') := Set.range (fun x : H ⊕ Unit ↦ augMk O H a m m' (MvPolynomial.X x))
  have his : ∀ z ∈ s, IsIntegral O z := by
    rintro _ ⟨x, rfl⟩; rcases x with h | ⟨⟩
    · exact ⟨Polynomial.X ^ (m * Fintype.card T) - Polynomial.C 1,
        Polynomial.monic_X_pow_sub_C (1 : O) (mul_pos hm Fintype.card_pos).ne', by simp [aug_chart_coord_pow_eq_one h]⟩
    · by_cases h0 : (0 : T) - a ∈ H
      · exact ⟨Polynomial.X ^ (m' * (m * Fintype.card T)) - Polynomial.C 1,
          Polynomial.monic_X_pow_sub_C (1 : O) (mul_pos hm' (mul_pos hm Fintype.card_pos)).ne', by
          simp [show augMk O H a m m' (MvPolynomial.X (Sum.inr ())) ^ (m' * (m * Fintype.card T)) = 1 by
            rw [pow_mul, aug_chart_coord_inr_pow, dite_eq_left h0, ← pow_mul, mul_comm m', pow_mul, aug_chart_coord_pow_eq_one, one_pow]]⟩
      · exact ⟨Polynomial.X ^ m', Polynomial.monic_X_pow m', by
          simp [show augMk O H a m m' (MvPolynomial.X (Sum.inr ())) ^ m' = 0 by rw [aug_chart_coord_inr_pow, dite_eq_right h0, zero_pow hm'.ne']]⟩
  have h_all (p : MvPolynomial (H ⊕ Unit) O) : augMk O H a m m' p ∈ Algebra.adjoin O s := by
    induction p using MvPolynomial.induction_on with
    | C c => exact Subalgebra.algebraMap_mem _ c | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p x hp => rw [map_mul]; exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨x, rfl⟩)
  rw [Module.finite_def, ← Algebra.top_toSubmodule, ← eq_top_iff.mpr fun z _ ↦ by obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z; exact h_all p]
  exact fg_adjoin_of_finite (Set.finite_range _) his

theorem exists_finite_closedImmersion_augCuspChar_pow (O : Type) [CommRing O] {T : Type} [AddCommGroup T] [Fintype T]
    (H : AddSubgroup T) (a : T) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') :
    ∃ ι : Spec (CommRingCat.of (augCuspCharPowRing O H a m m')) ⟶ ProjSpace (T ⊕ Unit) ⨯ Spec (CommRingCat.of O),
      IsClosedImmersion ι ∧ IsFinite (ι ≫ prod.snd) ∧ Set.range ι = augCuspCharClosed O H a m m' := by
  classical
  let R := augCuspCharPowRing O H a m m'; let y : H ⊕ Unit → R := fun x ↦ augMk O H a m m' (MvPolynomial.X x)
  let v : T ⊕ Unit → R := fun x ↦ match x with
    | Sum.inl k => if hk : k - a ∈ H then y (Sum.inl ⟨k - a, hk⟩) else 0 | Sum.inr () => y (Sum.inr ())
  have hva : v (Sum.inl a) = 1 := by simp only [v, sub_self, H.zero_mem, ↓reduceDIte]; exact aug_chart_coord_zero
  have hv_unit : IsUnit (v (Sum.inl a)) := hva ▸ isUnit_one
  have hv_coset (h : H) : v (Sum.inl (a + h.1)) = y (Sum.inl h) := by
    simp only [v, show a + h.1 - a ∈ H by simp, ↓reduceDIte]; congr 2; ext; simp
  have hv_zero {k : T} (hk : k ∉ a +ᵥ (H : Set T)) : v (Sum.inl k) = 0 := by simp [v, show k - a ∉ H from fun hm ↦ hk ⟨k - a, hm, by simp [vadd_eq_add]⟩]
  have hv_pow_mul (h₁ h₂ : H) : (v (Sum.inl (a + h₁.1)) * v (Sum.inl (a + h₂.1))) ^ m = (v (Sum.inl a) * v (Sum.inl (a + (h₁.1 + h₂.1)))) ^ m := by
    rw [hv_coset h₁, hv_coset h₂, hva, one_mul, show a + (h₁.1 + h₂.1) = a + (h₁ + h₂).1 from rfl, hv_coset (h₁ + h₂)]; exact aug_chart_coord_mul_pow h₁ h₂
  let b : Spec (.of R) ⟶ Spec (.of O) := Spec.map (CommRingCat.ofHom (algebraMap O R))
  obtain ⟨ι, hι_snd, hι_coords⟩ := ProjSpace.exists_isHomogeneousCoords b hv_unit
  have h_fin_b : IsFinite b := by rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]; exact moduleFinite_augCuspCharPowRing O H a hm hm'
  have h_mono : Mono ι := by
    refine ⟨fun {Y} f g hfg ↦ Y.affineCover.hom_ext f g fun i ↦ ?_⟩
    obtain ⟨α, hα⟩ := Spec.map_surjective (Y.affineCover.f i ≫ f); obtain ⟨β, hβ⟩ := Spec.map_surjective (Y.affineCover.f i ≫ g)
    have hαβ : Spec.map α ≫ ι = Spec.map β ≫ ι := (congrArg (· ≫ ι) hα).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (Y.affineCover.f i ≫ ·) hfg).trans <| (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ι) hβ.symm)
    have h_base : α.hom.comp (algebraMap O R) = β.hom.comp (algebraMap O R) := by
      have h_snd := congrArg (· ≫ prod.snd) hαβ; simp only [Category.assoc, hι_snd, b, ← Spec.map_comp] at h_snd; simpa [CommRingCat.hom_ext_iff] using Spec.map_injective h_snd
    have h_coord (j : T ⊕ Unit) : α (v j) = β (v j) := by
      have ht := congrArg (fun f' ↦ ((AugB T).pull prod.fst).transition (Sum.inl a) j _ f') hαβ
      rw [(hι_coords.map (i := Sum.inl a) isProjEmbedding_projSpace.isLinearSystem hv_unit α).transition_eq_mul_inverse (j := Sum.inl a) (hv_unit.map α.hom),
        (hι_coords.map (i := Sum.inl a) isProjEmbedding_projSpace.isLinearSystem hv_unit β).transition_eq_mul_inverse (j := Sum.inl a) (hv_unit.map β.hom)] at ht; simpa [hva] using ht
    exact hα.symm.trans <| (congrArg Spec.map (CommRingCat.hom_ext <| Ideal.Quotient.ringHom_ext <| MvPolynomial.ringHom_ext
      (fun c ↦ RingHom.congr_fun h_base c) fun x ↦ x.recOn (fun h ↦ by simpa [hv_coset h] using h_coord (Sum.inl (a + h.1)))
        (fun _ ↦ by simpa [v] using h_coord (Sum.inr ())))).trans hβ
  refine ⟨ι, (IsClosedImmersion.iff_isProper_and_mono ι).2 ⟨isProper_of_comp_snd ι (by rw [hι_snd]; infer_instance), h_mono⟩,
    by simpa [hι_snd] using h_fin_b, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩; exact image_mem_of_coords hv_unit hι_coords (augCuspCharClosed O H a m m')
      (fun t _ ht ↦ coords_landsIn_augCuspCharClosed t ht (by simp [hva]) (fun hk ↦ by simp [hv_zero hk])
        (fun h₁ h₂ ↦ by simp [← map_mul, ← map_pow, hv_pow_mul h₁ h₂])
        (by simp [← map_pow, show v (Sum.inr ()) ^ m' = v (Sum.inl 0) ^ m' from by simpa [v, y] using aug_chart_coord_inr_pow (O := O) (H := H) (a := a) (m := m) (m' := m')])) x
  · intro z hz; refine mem_range_of_coords_lift hv_unit hι_snd hι_coords (augCuspCharClosed_subset_chart_a O H a hm hm' hz) fun {K} _ pz ha_in hfz ↦ ?_
    let w : T ⊕ Unit → K := fun j ↦ (AugB T).transition (Sum.inl a) j (.of K) (pz ≫ prod.fst)
    have hw_a : w (Sum.inl a) = 1 := (AugB T).transition_self (Sum.inl a) (.of K) _ ha_in
    have hw_zero {k : T} (hk : k ∉ a +ᵥ (H : Set T)) : w (Sum.inl k) = 0 :=
      (X_mem_asHomogeneousIdeal_iff ha_in (Sum.inl k)).1 (hfz ▸ hz (Ideal.subset_span (Or.inl (Or.inl ⟨k, hk, rfl⟩))))
    have hw_pow_inr : w (Sum.inr ()) ^ m' = w (Sum.inl 0) ^ m' := by simpa [w, sub_eq_zero] using
      (pow_sub_pow_mem_asHomogeneousIdeal_iff ha_in (Sum.inr ()) (Sum.inl 0) m').1 (hfz ▸ hz (Ideal.subset_span (Or.inr rfl)))
    let _ : Algebra O K := (Spec.preimage (pz ≫ prod.snd)).hom.toAlgebra
    let φ_poly : MvPolynomial (H ⊕ Unit) O →ₐ[O] K := MvPolynomial.aeval fun x ↦ match x with | Sum.inl h => w (Sum.inl (a + h.1)) | Sum.inr () => w (Sum.inr ())
    have h_ker : augCuspCharPowIdeal O H a m m' ≤ RingHom.ker φ_poly.toRingHom := by
      rw [augCuspCharPowIdeal, Ideal.span_le]; rintro p ((hp | ⟨h₁, h₂, rfl⟩) | hp)
      · rw [Set.mem_singleton_iff] at hp; subst hp; simp [RingHom.mem_ker, φ_poly, hw_a]
      · simp [RingHom.mem_ker, φ_poly, show (w (Sum.inl (a + h₁.1)) * w (Sum.inl (a + h₂.1))) ^ m = w (Sum.inl (a + (h₁.1 + h₂.1))) ^ m from by
          simpa [w, hw_a, sub_eq_zero] using (pow_binomial_mem_asHomogeneousIdeal_iff ha_in _ _ _ m).1 (hfz ▸ hz (Ideal.subset_span (Or.inl (Or.inr ⟨h₁, h₂, rfl⟩))))]
      · rw [Set.mem_singleton_iff] at hp; subst hp; split_ifs with h0
        · simp [RingHom.mem_ker, φ_poly, hw_pow_inr]
        · exact by have hnot : (0 : T) ∉ a +ᵥ (H : Set T) := fun ⟨h, hh, hh_eq⟩ ↦ h0 (by rw [← hh_eq]; simpa [vadd_eq_add] using H.neg_mem hh); simp [RingHom.mem_ker, φ_poly, hw_pow_inr, hw_zero hnot]
    let ψ_alg : R →ₐ[O] K := Ideal.Quotient.liftₐ (augCuspCharPowIdeal O H a m m') φ_poly h_ker
    refine ⟨CommRingCat.ofHom ψ_alg.toRingHom, CommRingCat.hom_ext (RingHom.ext fun c ↦ ψ_alg.commutes c), funext fun j ↦ ?_⟩
    rcases j with k | ⟨⟩
    · by_cases hk : k - a ∈ H
      · change ψ_alg (v (Sum.inl k)) = w (Sum.inl k); rw [show v (Sum.inl k) = y (Sum.inl ⟨k - a, hk⟩) from by simp [v, hk]]
        change φ_poly (MvPolynomial.X (Sum.inl ⟨k - a, hk⟩)) = w (Sum.inl k); simp [φ_poly]
      · exact by have hnot : k ∉ a +ᵥ (H : Set T) := fun ⟨h, hh, hh_eq⟩ ↦ hk (by simpa [← hh_eq, vadd_eq_add] using hh); change ψ_alg (v (Sum.inl k)) = w (Sum.inl k); simp [v, hk, hw_zero hnot]
    · change φ_poly (MvPolynomial.X (Sum.inr ())) = w (Sum.inr ()); simp [φ_poly]

theorem exists_finite_closedImmersion_rmAugCuspCharLocus (O : Type) [CommRing O] (T : Type) [AddCommGroup T] [Fintype T]
    {y : (ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) : Scheme.{0})} (hy : y ∈ rmAugCuspCharLocus O T) :
    ∃ (Z : Scheme.{0}) (ι : Z ⟶ ProjSpace (T ⊕ Unit) ⨯ Spec (CommRingCat.of O)), IsClosedImmersion ι ∧ IsFinite (ι ≫ prod.snd) ∧ y ∈ Set.range ι := by
  rcases hy with hy_star | hy_even
  · obtain ⟨ι, hι_cl, hι_fin, hι_rng⟩ := exists_finite_closedImmersion_rmAugStar O T; exact ⟨Spec (.of O), ι, hι_cl, hι_fin, hι_rng.symm.subset hy_star⟩
  · simp only [Set.mem_iUnion] at hy_even; obtain ⟨H, _, a, hy_cusp⟩ := hy_even
    obtain ⟨ι, hι_cl, hι_fin, hι_rng⟩ := exists_finite_closedImmersion_augCuspChar_pow O H a
      (m := 2 * Fintype.card T) (m' := 8 * Fintype.card T) (mul_pos two_pos Fintype.card_pos) (mul_pos (by norm_num) Fintype.card_pos)
    exact ⟨_, ι, hι_cl, hι_fin, hι_rng.symm.subset hy_cusp⟩

theorem finite_fiber_rmAugCuspCharLocus (O : Type) [CommRing O] (T : Type) [AddCommGroup T] [Fintype T] (s : Spec (CommRingCat.of O)) :
    (rmAugCuspCharLocus O T ∩ (prod.snd : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ _) ⁻¹' {s}).Finite := by
  have : Finite (AddSubgroup T) := Finite.of_injective _ SetLike.coe_injective
  obtain ⟨ι0, -, hι0_fin, hι0_rng⟩ := exists_finite_closedImmersion_rmAugStar O T
  rw [rmAugCuspCharLocus, Set.union_inter_distrib_right]
  refine (finite_fiber_of_range_eq hι0_fin hι0_rng s).union ?_; simp only [Set.iUnion_inter]
  refine Set.finite_iUnion fun H ↦ Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun a ↦ ?_
  obtain ⟨ι, -, hι_fin, hι_rng⟩ := exists_finite_closedImmersion_augCuspChar_pow O H a
    (m := 2 * Fintype.card T) (m' := 8 * Fintype.card T) (mul_pos two_pos Fintype.card_pos) (mul_pos (by norm_num) Fintype.card_pos)
  exact finite_fiber_of_range_eq hι_fin hι_rng s

end Lib.HilbertModularForms.Geometry.Engine
