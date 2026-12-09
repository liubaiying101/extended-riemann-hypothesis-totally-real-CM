module

public import Lib.HilbertModularForms.Geometry.Engine.GradedInvariantVeronese
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import Lib.HilbertModularForms.Geometry.Engine.EquivariantPiSegre
import Lib.HilbertModularForms.Geometry.Engine.GradedInvariantAwayFinite
import Mathlib.Tactic.Lemma

/-!
# Projective Group Actions, Invariant Open Cover, and Veronese Lifts

Given a commutative Noetherian domain `O`, a finite group `G` acting on a finite set `κ`, and
`vg : GradedVeroneseData O κ G`:
1. Defines `projPermAction O κ G : G →* Aut (Proj (homogeneousSubmodule κ O))`.
2. Constructs the invariant affine open cover `vgOpenCover O κ G vg` of
   `Proj (homogeneousSubmodule κ O)` by `D₊(vg.gens t)`.
3. Proves `veroneseLift_finite`: `Away (homogeneousSubmodule κ O) (vgElem t)` is finite over
   `Away (homogeneousSubmodule vg.T O) (X t)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization MvPolynomial
  TauCeti.MvPolynomial

namespace Lib.HilbertModularForms.Geometry.Engine

attribute [local instance] MvPolynomial.gradedAlgebra

section ProjAction

variable (O κ : Type) [CommRing O]

/-- Graded ring automorphism of `homogeneousSubmodule κ O` induced by `e : κ ≃ κ`. -/
noncomputable def mvGradedRename (e : κ ≃ κ) :
    homogeneousSubmodule κ O →+*ᵍ homogeneousSubmodule κ O where
  toRingHom := (MvPolynomial.rename e).toRingHom
  map_mem hp := by
    rw [mem_homogeneousSubmodule] at hp ⊢
    exact hp.rename_isHomogeneous

lemma mvGradedRename_irrelevant_le (e : κ ≃ κ) :
    HomogeneousIdeal.irrelevant (homogeneousSubmodule κ O) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule κ O)).map (mvGradedRename O κ e) := by
  change (HomogeneousIdeal.irrelevant (homogeneousSubmodule κ O)).toIdeal ≤
    ((HomogeneousIdeal.irrelevant (homogeneousSubmodule κ O)).toIdeal).map
      (MvPolynomial.rename e).toRingHom
  rw [irrelevant_eq_span_X, Ideal.span_le]
  rintro _ ⟨k, rfl⟩
  have h : (X k : MvPolynomial κ O) = (MvPolynomial.rename e).toRingHom (X (e.symm k)) := by
    simp
  rw [h]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨e.symm k, rfl⟩)

/-- Projective automorphism of `Proj (homogeneousSubmodule κ O)` induced by `e : κ ≃ κ`. -/
noncomputable def projRename (e : κ ≃ κ) :
    Proj (homogeneousSubmodule κ O) ⟶ Proj (homogeneousSubmodule κ O) :=
  Proj.map (mvGradedRename O κ e) (mvGradedRename_irrelevant_le O κ e)

lemma projRename_one : projRename O κ 1 = 𝟙 _ := by
  have hid : mvGradedRename O κ 1 = GradedRingHom.id _ := by
    apply GradedRingHom.toRingHom_injective; apply MvPolynomial.ringHom_ext <;> simp [mvGradedRename]
  exact (Proj.map_congr hid _ _).trans Proj.map_id

lemma projRename_comp (e₁ e₂ : κ ≃ κ) :
    projRename O κ (e₁ * e₂) = projRename O κ e₁ ≫ projRename O κ e₂ := by
  have hcomp : mvGradedRename O κ (e₁ * e₂) =
      (mvGradedRename O κ e₁).comp (mvGradedRename O κ e₂) := by
    apply GradedRingHom.toRingHom_injective; apply MvPolynomial.ringHom_ext <;> simp [mvGradedRename]
  exact (Proj.map_congr hcomp _ _).trans (Proj.map_comp _ _ _ _)

/-- `Aut`-valued left `G`-action on `Proj (homogeneousSubmodule κ O)`. -/
noncomputable def projPermAction (G : Type) [Group G] [MulAction G κ] :
    G →* Aut (Proj (homogeneousSubmodule κ O)) where
  toFun g :=
    { asIso :=
        { hom := projRename O κ (MulAction.toPermHom G κ g⁻¹)
          inv := projRename O κ (MulAction.toPermHom G κ g)
          hom_inv_id := by
            rw [← projRename_comp, ← map_mul, inv_mul_cancel, map_one, projRename_one]
          inv_hom_id := by
            rw [← projRename_comp, ← map_mul, mul_inv_cancel, map_one, projRename_one] } }
  map_one' := by
    ext1; apply Iso.ext
    change projRename O κ (MulAction.toPermHom G κ (1 : G)⁻¹) = 𝟙 _
    rw [inv_one, map_one, projRename_one]
  map_mul' g h := by
    ext1; apply Iso.ext
    change projRename O κ (MulAction.toPermHom G κ (g * h)⁻¹) =
      projRename O κ (MulAction.toPermHom G κ h⁻¹) ≫
        projRename O κ (MulAction.toPermHom G κ g⁻¹)
    rw [mul_inv_rev, map_mul, projRename_comp]

end ProjAction

section InvCover

variable (O κ G : Type) [CommRing O] [Group G] [MulAction G κ] (vg : GradedVeroneseData O κ G)

abbrev vgElem (t : vg.T) : MvPolynomial κ O :=
  ((vg.gens t : invSubalgebra O κ G) : MvPolynomial κ O)

lemma vgElem_mem (t : vg.T) : vgElem O κ G vg t ∈ homogeneousSubmodule κ O vg.D :=
  (mem_invSubmodule O κ G).mp (vg.gens t).2

/-- The basic opens of the Veronese invariant generators cover `Proj (homogeneousSubmodule κ O)`. -/
theorem iSup_basicOpen_vg_eq_top [Fintype G] :
    ⨆ t : vg.T, Proj.basicOpen (homogeneousSubmodule κ O) (vgElem O κ G vg t) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  have hcov := iSup_basicOpen_inv_eq_top O κ G
  obtain ⟨⟨⟨d, hd⟩, ⟨b, hb⟩⟩, hxb⟩ :=
    TopologicalSpace.Opens.mem_iSup.mp (hcov.ge (Set.mem_univ x))
  have hpow_not : (b : MvPolynomial κ O) ^ vg.D ∉ x.asHomogeneousIdeal :=
    fun hm ↦ hxb (x.isPrime.mem_of_pow_mem _ hm)
  have hspan := vg.pow_D_mem_span d hd b hb
  have himg := Ideal.mem_map_of_mem (invSubalgebra O κ G).val.toRingHom hspan
  rw [Ideal.map_span] at himg
  have hnot_sub : ¬ ((invSubalgebra O κ G).val.toRingHom ''
      Set.range (fun t : vg.T ↦ (vg.gens t : invSubalgebra O κ G)) ⊆
        (x.asHomogeneousIdeal : Set _)) :=
    fun hsub ↦ hpow_not (Ideal.span_le.mpr hsub himg)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, hnt⟩ := hnot_sub
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨t, hnt⟩

/-- Open cover of `Proj (homogeneousSubmodule κ O)` by the standard charts `D₊(vg.gens t)`. -/
noncomputable def vgOpenCover [Fintype G] : (Proj (homogeneousSubmodule κ O)).OpenCover where
  I₀ := vg.T
  X t := Spec (.of (Away (homogeneousSubmodule κ O) (vgElem O κ G vg t)))
  f t := Proj.awayι (homogeneousSubmodule κ O) (vgElem O κ G vg t) (vgElem_mem O κ G vg t) vg.hD
  mem₀ := by
    refine ⟨fun x ↦ ?_, fun _ _ ⟨t⟩ ↦ inferInstance⟩
    obtain ⟨t, ht⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((iSup_basicOpen_vg_eq_top O κ G vg).ge (Set.mem_univ x))
    have ht' : x ∈ (Proj.awayι (homogeneousSubmodule κ O) (vgElem O κ G vg t)
        (vgElem_mem O κ G vg t) vg.hD).opensRange := by
      rwa [Proj.opensRange_awayι]
    obtain ⟨y, hy⟩ := ht'
    exact ⟨_, Scheme.forget.map (Proj.awayι _ _ _ _), ⟨⟨t⟩⟩, y, hy⟩

end InvCover

section VeroneseLifts

variable (O κ G : Type) [CommRing O] [Group G] [MulAction G κ] (vg : GradedVeroneseData O κ G)

noncomputable def veroneseEval (t : vg.T) :
    MvPolynomial vg.T O →+* Away (homogeneousSubmodule κ O) (vgElem O κ G vg t) :=
  eval₂Hom (algebraMap O _) fun s ↦
    Away.mk (homogeneousSubmodule κ O) (vgElem_mem O κ G vg t) 1 (vgElem O κ G vg s)
      (by simpa [one_smul] using vgElem_mem O κ G vg s)

lemma veroneseEval_self (t : vg.T) : veroneseEval O κ G vg t (X t) = 1 := by
  simp only [veroneseEval, eval₂Hom_X']; exact Away.mk_self _ _

noncomputable def veroneseLift (t : vg.T) :
    Away (homogeneousSubmodule vg.T O) (X t) →+*
      Away (homogeneousSubmodule κ O) (vgElem O κ G vg t) :=
  Away.lift (homogeneousSubmodule vg.T O) (veroneseEval O κ G vg t)
    (by simp [veroneseEval_self])

private noncomputable def veroneseEvalInv (t : vg.T) :
    MvPolynomial vg.T O →+* Away (invSubmodule O κ G) (vg.gens t : invSubalgebra O κ G) :=
  eval₂Hom (algebraMap O _) fun s ↦
    Away.mk (invSubmodule O κ G) (vg.gens t).2 1 (vg.gens s : invSubalgebra O κ G) (by simp)

private lemma veroneseEvalInv_self (t : vg.T) : veroneseEvalInv O κ G vg t (X t) = 1 := by
  simp only [veroneseEvalInv, eval₂Hom_X']; exact Away.mk_self _ _

private noncomputable def veroneseLiftInv (t : vg.T) :
    Away (homogeneousSubmodule vg.T O) (X t) →+*
      Away (invSubmodule O κ G) (vg.gens t : invSubalgebra O κ G) :=
  Away.lift (homogeneousSubmodule vg.T O) (veroneseEvalInv O κ G vg t)
    (by simp [veroneseEvalInv_self])

private lemma aeval_vgGens_mem {k : ℕ} {p : MvPolynomial vg.T O}
    (hp : p ∈ homogeneousSubmodule vg.T O k) :
    MvPolynomial.aeval (fun s : vg.T ↦ (vg.gens s : invSubalgebra O κ G)) p ∈
      invSubmodule O κ G (k • vg.D) := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd ↦ ?_
  have hdeg := ((mem_homogeneousSubmodule _ _).mp hp) (Finsupp.mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  rw [MvPolynomial.aeval_monomial, Algebra.smul_def]
  have hprod : (d.prod fun s e ↦ (vg.gens s : invSubalgebra O κ G) ^ e) ∈
      invSubmodule O κ G (k • vg.D) := by
    rw [← hdeg, smul_eq_mul, show (d.sum fun _ e ↦ e) * vg.D = d.sum fun _ e ↦ e • vg.D by
      rw [Finsupp.sum, Finset.sum_mul]; rfl]
    exact SetLike.prod_pow_mem_graded (invSubmodule O κ G) (fun _ ↦ vg.D)
      (fun s ↦ (vg.gens s : invSubalgebra O κ G)) d fun s _ ↦ (vg.gens s).2
  simpa using SetLike.mul_mem_graded
    (SetLike.algebraMap_mem_graded (invSubmodule O κ G) (p.coeff d)) hprod

private lemma veroneseEvalInv_hom_eq (t : vg.T) {k : ℕ} {p : MvPolynomial vg.T O}
    (hp : p ∈ homogeneousSubmodule vg.T O k) :
    veroneseEvalInv O κ G vg t p =
      Away.mk (invSubmodule O κ G) (vg.gens t).2 k
        (MvPolynomial.aeval (fun s : vg.T ↦ (vg.gens s : invSubalgebra O κ G)) p)
        (aeval_vgGens_mem O κ G vg hp) := by
  apply HomogeneousLocalization.val_injective
  let L := Localization.Away (vg.gens t : invSubalgebra O κ G)
  let φ : invSubalgebra O κ G →+* L := algebraMap _ _
  let c : L := IsLocalization.Away.invSelf (vg.gens t : invSubalgebra O κ G)
  have hcomp : (algebraMap (Away (invSubmodule O κ G) (vg.gens t : invSubalgebra O κ G)) L).comp
        (veroneseEvalInv O κ G vg t) =
      eval₂Hom (φ.comp (algebraMap O (invSubalgebra O κ G)))
        (fun s ↦ c * φ (vg.gens s : invSubalgebra O κ G)) := by
    apply ringHom_ext
    · intro r
      rw [RingHom.comp_apply]; dsimp only [veroneseEvalInv]
      rw [eval₂Hom_C, eval₂Hom_C, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
      exact (HomogeneousLocalization.val_algebraMap _ _ r).trans
        (IsScalarTower.algebraMap_apply O ↥(invSubalgebra O κ G) L r)
    · intro s
      rw [RingHom.comp_apply]; dsimp only [veroneseEvalInv]
      rw [eval₂Hom_X', HomogeneousLocalization.algebraMap_apply, Away.val_mk, eval₂Hom_X']
      dsimp only [c, φ, IsLocalization.Away.invSelf]
      rw [← Localization.mk_eq_mk', ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
      congr 1; · rw [one_mul]
      · ext; simp
  have heval : eval₂Hom (φ.comp (algebraMap O (invSubalgebra O κ G)))
      (fun s ↦ φ (vg.gens s : invSubalgebra O κ G)) =
      φ.comp (MvPolynomial.aeval (fun s : vg.T ↦ (vg.gens s : invSubalgebra O κ G))).toRingHom := by
    apply ringHom_ext <;> simp
  change ((algebraMap _ L).comp (veroneseEvalInv O κ G vg t)) p = _
  rw [hcomp]
  have hpn : p.IsHomogeneous k := (mem_homogeneousSubmodule _ _).mp hp
  change eval₂ (φ.comp (algebraMap O _)) (fun s ↦ c * φ (vg.gens s : invSubalgebra O κ G)) p = _
  rw [hpn.eval₂_const_mul]
  change c ^ k * eval₂Hom _ _ p = _
  rw [heval, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Away.val_mk]
  dsimp only [c, φ, IsLocalization.Away.invSelf]
  rw [← Localization.mk_eq_mk', ← Localization.mk_one_eq_algebraMap, Localization.mk_pow,
    Localization.mk_mul, one_pow, one_mul, mul_one]
  congr 1

private lemma veroneseLiftInv_surjective (t : vg.T) :
    Function.Surjective (veroneseLiftInv O κ G vg t) := by
  intro z
  obtain ⟨k, b, hb, rfl⟩ := Away.mk_surjective (invSubmodule O κ G) (vg.gens t).2 z
  cases k with
  | zero =>
    obtain ⟨c, hc⟩ := invSubmodule_zero_surj O κ G ⟨b, by simpa using hb⟩
    refine ⟨algebraMap O _ c, ?_⟩
    have hbalg : algebraMap O (invSubalgebra O κ G) c = b := Subtype.ext hc
    have hC0 : (algebraMap O (Away (homogeneousSubmodule vg.T O) (X t))) c =
        Away.mk (homogeneousSubmodule vg.T O) (mem_X O t) 0 (MvPolynomial.C c)
          ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_C vg.T c)) := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_algebraMap, Away.val_mk,
        IsScalarTower.algebraMap_apply O (MvPolynomial vg.T O)
          (Localization.Away (X t : MvPolynomial vg.T O)),
        MvPolynomial.algebraMap_eq, ← Localization.mk_one_eq_algebraMap]
      exact congrArg (Localization.mk _) (Subtype.ext (pow_zero _).symm)
    rw [hC0, veroneseLiftInv, Away.lift_mk]
    apply HomogeneousLocalization.val_injective
    simp only [veroneseEvalInv, eval₂Hom_C, pow_zero, inv_one, Units.val_one, mul_one]
    rw [HomogeneousLocalization.val_algebraMap, Away.val_mk,
      IsScalarTower.algebraMap_apply O (invSubalgebra O κ G)
        (Localization.Away (vg.gens t : invSubalgebra O κ G)),
      hbalg, ← Localization.mk_one_eq_algebraMap]
    exact congrArg (Localization.mk b) (Subtype.ext (pow_zero _).symm)
  | succ k =>
    have hb' : b ∈ invSubmodule O κ G ((k + 1) * vg.D) := by simpa [smul_eq_mul] using hb
    obtain ⟨p, hp, rfl⟩ := vg.gradeMul_surj (k + 1) (Nat.succ_pos _) b hb'
    refine ⟨Away.mk (homogeneousSubmodule vg.T O) (mem_X O t) (k + 1) p (by simpa using hp), ?_⟩
    have h1 := veroneseEvalInv_hom_eq O κ G vg t (by simpa using hp)
    have h2 : veroneseEvalInv O κ G vg t (X t) = 1 := veroneseEvalInv_self O κ G vg t
    rw [veroneseLiftInv, Away.lift_mk, h1]
    have hu : ∀ h : IsUnit (veroneseEvalInv O κ G vg t (X t)),
        (↑(h.unit ^ (k + 1))⁻¹ : Away (invSubmodule O κ G) (vg.gens t : invSubalgebra O κ G)) =
          1 := fun h ↦ by
      rw [show h.unit = 1 from Units.ext (h.unit_spec.trans h2), one_pow, inv_one, Units.val_one]
    rw [hu, mul_one]

/-- `Away (homogeneousSubmodule κ O) (vgElem t)` is a finite module over
`Away (homogeneousSubmodule vg.T O) (X t)` via `veroneseLift`. -/
theorem veroneseLift_finite [IsDomain O] [IsNoetherianRing O] [Fintype κ] [Fintype G] (t : vg.T) :
    let _ : Algebra (Away (homogeneousSubmodule vg.T O) (X t))
      (Away (homogeneousSubmodule κ O) (vgElem O κ G vg t)) :=
      (veroneseLift O κ G vg t).toAlgebra
    Module.Finite (Away (homogeneousSubmodule vg.T O) (X t))
      (Away (homogeneousSubmodule κ O) (vgElem O κ G vg t)) := by
  let _ : Algebra (Away (homogeneousSubmodule vg.T O) (X t))
      (Away (homogeneousSubmodule κ O) (vgElem O κ G vg t)) :=
    (veroneseLift O κ G vg t).toAlgebra
  let f_map : Away (invSubmodule O κ G) (vg.gens t : invSubalgebra O κ G) →+*
      Away (homogeneousSubmodule κ O) (vgElem O κ G vg t) :=
    Away.map (invGradedVal O κ G) (vg.gens t : invSubalgebra O κ G)
  have hmem_comap : (vg.gens t : invSubalgebra O κ G) ∈
      Submonoid.comap (invGradedVal O κ G).toRingHom
        (Submonoid.powers (vgElem O κ G vg t)) :=
    Submonoid.mem_comap.mpr (Submonoid.mem_powers (vgElem O κ G vg t))
  have hf_val (z : Away (invSubmodule O κ G) (vg.gens t : invSubalgebra O κ G)) :
      (f_map z).val = IsLocalization.map (Localization.Away (vgElem O κ G vg t))
        (invGradedVal O κ G).toRingHom (Submonoid.powers_le.mpr hmem_comap) z.val :=
    HomogeneousLocalization.val_map (invGradedVal O κ G)
      (Submonoid.powers_le.mpr hmem_comap) z
  have hcomp : veroneseEval O κ G vg t = f_map.comp (veroneseEvalInv O κ G vg t) := by
    apply ringHom_ext
    · intro r
      apply HomogeneousLocalization.val_injective
      rw [RingHom.comp_apply, hf_val]
      dsimp only [veroneseEval, veroneseEvalInv]
      rw [eval₂Hom_C, eval₂Hom_C, HomogeneousLocalization.val_algebraMap,
        HomogeneousLocalization.val_algebraMap,
        IsScalarTower.algebraMap_apply O (MvPolynomial κ O)
          (Localization.Away (vgElem O κ G vg t)),
        IsScalarTower.algebraMap_apply O ↥(invSubalgebra O κ G)
          (Localization.Away (vg.gens t : invSubalgebra O κ G)),
        IsLocalization.map_eq]
      rfl
    · intro s
      apply HomogeneousLocalization.val_injective
      rw [RingHom.comp_apply, hf_val]
      dsimp only [veroneseEval, veroneseEvalInv]
      rw [eval₂Hom_X', eval₂Hom_X', Away.val_mk, Away.val_mk,
        Localization.mk_eq_mk', Localization.mk_eq_mk', IsLocalization.map_mk']
      rfl
  have hfac : veroneseLift O κ G vg t = f_map.comp (veroneseLiftInv O κ G vg t) := by
    ext z
    obtain ⟨k, p, hp, rfl⟩ := Away.mk_surjective (homogeneousSubmodule vg.T O) (mem_X O t) z
    rw [RingHom.comp_apply]; dsimp only [veroneseLift, veroneseLiftInv]
    rw [Away.lift_mk, Away.lift_mk, map_mul]
    have hu1 : ∀ h : IsUnit (veroneseEval O κ G vg t (X t)),
        (↑(h.unit ^ k)⁻¹ : Away (homogeneousSubmodule κ O) (vgElem O κ G vg t)) = 1 := fun h ↦ by
      rw [show h.unit = 1 from Units.ext (h.unit_spec.trans (veroneseEval_self O κ G vg t)),
        one_pow, inv_one, Units.val_one]
    have hu2 : ∀ h : IsUnit (veroneseEvalInv O κ G vg t (X t)),
        (↑(h.unit ^ k)⁻¹ : Away (invSubmodule O κ G) (vg.gens t : invSubalgebra O κ G)) =
          1 := fun h ↦ by
      rw [show h.unit = 1 from Units.ext (h.unit_spec.trans (veroneseEvalInv_self O κ G vg t)),
        one_pow, inv_one, Units.val_one]
    rw [hu1, hu2, map_one, mul_one, mul_one]
    exact congrArg (fun φ : MvPolynomial vg.T O →+* _ ↦ (φ p).val) hcomp
  let _ : Algebra (Away (homogeneousSubmodule vg.T O) (X t))
      (Away (invSubmodule O κ G) (vg.gens t : invSubalgebra O κ G)) :=
    (veroneseLiftInv O κ G vg t).toAlgebra
  let _ : Algebra (Away (invSubmodule O κ G) (vg.gens t : invSubalgebra O κ G))
      (Away (homogeneousSubmodule κ O) (vgElem O κ G vg t)) :=
    f_map.toAlgebra
  have h1 : Module.Finite (Away (homogeneousSubmodule vg.T O) (X t))
      (Away (invSubmodule O κ G) (vg.gens t : invSubalgebra O κ G)) :=
    Module.Finite.of_surjective
      ({ toFun := veroneseLiftInv O κ G vg t
         map_add' := map_add _
         map_smul' := fun r x ↦ by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra] } :
        Away (homogeneousSubmodule vg.T O) (X t) →ₗ[Away (homogeneousSubmodule vg.T O) (X t)]
          Away (invSubmodule O κ G) (vg.gens t : invSubalgebra O κ G))
      (veroneseLiftInv_surjective O κ G vg t)
  have h2 : Module.Finite (Away (invSubmodule O κ G) (vg.gens t : invSubalgebra O κ G))
      (Away (homogeneousSubmodule κ O) (vgElem O κ G vg t)) :=
    invAway_finite O κ G (vg.gens t).2
  have : IsScalarTower (Away (homogeneousSubmodule vg.T O) (X t))
      (Away (invSubmodule O κ G) (vg.gens t : invSubalgebra O κ G))
      (Away (homogeneousSubmodule κ O) (vgElem O κ G vg t)) :=
    ⟨fun a b c ↦ by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hfac, mul_assoc]⟩
  exact @Module.Finite.trans (Away (homogeneousSubmodule vg.T O) (X t))
    (Away (invSubmodule O κ G) (vg.gens t : invSubalgebra O κ G))
    (Away (homogeneousSubmodule κ O) (vgElem O κ G vg t)) _ _ _ _ _ _ this h1 h2

end VeroneseLifts

end Lib.HilbertModularForms.Geometry.Engine
