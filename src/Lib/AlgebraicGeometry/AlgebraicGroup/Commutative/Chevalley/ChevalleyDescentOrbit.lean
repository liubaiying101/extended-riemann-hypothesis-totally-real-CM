module

public import TauCeti.AlgebraicGeometry.Descent.Open
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.ChevalleyDescentOrbitAux
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Stable Affine Open Neighborhoods for Quotient Descent (`ChevalleyDescentOrbit`)

Given a surjective morphism of descent data `q_K : baseChange p G ⟶ DB` over
`p : Spec (AlgebraicClosure k) ⟶ Spec k` with `k` perfect and `B_K` separated, quasi-compact, and
having affine opens containing any finite set of points, every point of `B_K` lies in a
`DB`-stable affine open (`exists_isStable_isAffine_open_of_quotient_descent`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

section Helpers

private lemma exists_isClosed_singleton_mem {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T0Space X] (C : Set X) (hC_closed : IsClosed C) (hC_ne : C.Nonempty) :
    ∃ x ∈ C, IsClosed ({x} : Set X) := by
  let S := { K : Set X | K.Nonempty ∧ IsClosed K ∧ K ⊆ C }
  rcases zorn_superset_nonempty S (fun c hcS hch hne ↦ by
      have hdir : DirectedOn (· ⊇ ·) c := fun A hA B hB ↦ by
        rcases hch.total hA hB with h | h
        · exact ⟨A, hA, Set.Subset.rfl, h⟩
        · exact ⟨B, hB, h, Set.Subset.rfl⟩
      refine ⟨⋂₀ c, ⟨?_, isClosed_sInter fun K hK ↦ (hcS hK).2.1, ?_⟩,
        fun K hK ↦ Set.sInter_subset_of_mem hK⟩
      · have : Nonempty c := hne.to_subtype
        exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir
          (fun K hK ↦ (hcS hK).1) (fun K hK ↦ (hcS hK).2.1.isCompact)
          (fun K hK ↦ (hcS hK).2.1)
      · obtain ⟨K₀, hK₀⟩ := hne
        exact (Set.sInter_subset_of_mem hK₀).trans (hcS hK₀).2.2)
      C ⟨hC_ne, hC_closed, Set.Subset.rfl⟩ with ⟨M, -, ⟨⟨x, hxM⟩, hM_closed, hM_sub⟩, hM_min⟩
  have hM_eq : M = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hxM, fun y hyM ↦ by
    have hcl_eq (z : X) (hz : z ∈ M) : closure {z} = M :=
      Set.Subset.antisymm (hM_closed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hz))
        (hM_min ⟨⟨z, subset_closure rfl⟩, isClosed_closure,
            (hM_closed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hz)).trans hM_sub⟩
          (hM_closed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hz)))
    have hxy : x ⤳ y := specializes_iff_closure_subset.mpr (by rw [hcl_eq x hxM, hcl_eq y hyM])
    have hyx : y ⤳ x := specializes_iff_closure_subset.mpr (by rw [hcl_eq x hxM, hcl_eq y hyM])
    exact (hxy.antisymm hyx).eq.symm⟩
  exact ⟨x, hM_sub hxM, hM_eq ▸ hM_closed⟩

private lemma finite_pullback_fst_preimage_of_isClosed
    (k : Type) [Field k] (G : Over (Spec (.of k))) [LocallyOfFiniteType G.hom]
    (z : G.left) (hz : IsClosed ({z} : Set G.left)) :
    let K := AlgebraicClosure k
    let p := Spec.map (CommRingCat.ofHom (algebraMap k K))
    ((pullback.fst G.hom p : ((Over.pullback p).obj G).left ⟶ G.left) ⁻¹' {z}).Finite := by
  intro K p
  let p_G : ((Over.pullback p).obj G).left ⟶ G.left := pullback.fst G.hom p
  have : IsClosedImmersion (G.left.fromSpecResidueField z) :=
    isClosed_singleton_iff_isClosedImmersion.mp hz
  have hfin_G : IsFinite (G.left.fromSpecResidueField z ≫ G.hom) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  let Z := pullback (G.left.fromSpecResidueField z) p_G
  have hpb : IsPullback (pullback.fst _ p_G) (pullback.snd _ p_G ≫ pullback.snd G.hom p)
      (G.left.fromSpecResidueField z ≫ G.hom) p :=
    (IsPullback.of_hasPullback (G.left.fromSpecResidueField z) p_G).paste_vert
      (IsPullback.of_hasPullback G.hom p)
  let fZ := pullback.snd (G.left.fromSpecResidueField z) p_G ≫ pullback.snd G.hom p
  have hfin_Z : IsFinite fZ := by dsimp only [fZ]; exact MorphismProperty.of_isPullback hpb hfin_G
  have : IsAffine Z := isAffine_of_isAffineHom fZ
  have hfin_app : fZ.appTop.hom.Finite := Scheme.Hom.finite_appTop fZ
  algebraize [((Scheme.ΓSpecIso (.of K)).inv ≫ fZ.appTop).hom]
  have : Module.Finite K Γ(Z, ⊤) := RingHom.finite_algebraMap.mp (by
    rw [RingHom.algebraMap_toAlgebra]
    exact RingHom.Finite.comp hfin_app
      (RingHom.Finite.of_surjective _ (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.surjective))
  have : IsArtinian K Γ(Z, ⊤) := inferInstance
  have : IsArtinianRing Γ(Z, ⊤) := isArtinian_of_tower K inferInstance
  have : Finite (PrimeSpectrum Γ(Z, ⊤)) := inferInstance
  have : Finite Z := (Equiv.finite_iff
    (Z.isoSpec.hom.homeomorph.toEquiv.trans (Equiv.refl (PrimeSpectrum Γ(Z, ⊤))))).mpr inferInstance
  have hrange : Set.range (pullback.snd (G.left.fromSpecResidueField z) p_G) = p_G ⁻¹' {z} := by
    rw [Scheme.Pullback.range_snd, G.left.range_fromSpecResidueField]
  exact hrange ▸ Set.finite_range _

private lemma galois_orbit_transitive_on_fiber
    (k k' : Type) [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k'] [IsGalois k k']
    (G : Over (Spec (.of k))) :
    let p' := Spec.map (CommRingCat.ofHom (algebraMap k k'))
    let G' := (Over.pullback p').obj G
    let π : G'.left ⟶ G.left := pullback.fst G.hom p'
    ∀ w₁ w₂ : G'.left, π w₁ = π w₂ → ∃ τ : k' ≃ₐ[k] k',
      pullback.lift π (G'.hom ≫ Spec.map (CommRingCat.ofHom τ.toRingHom))
        (by rw [Category.assoc, ← Spec.map_comp,
              show CommRingCat.ofHom (algebraMap k k') ≫ CommRingCat.ofHom τ.toRingHom =
                CommRingCat.ofHom (algebraMap k k') from by ext x; exact τ.commutes x,
              pullback.condition]; rfl) w₁ = w₂ := by
  intro p' G' π w₁ w₂ hπ
  obtain ⟨U, hU, hw₁U, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (π w₁))
  let V : G'.left.Opens := π ⁻¹ᵁ U
  have : IsAffineHom p' := inferInstanceAs (IsAffineHom (Spec.map _))
  have : IsAffineHom π := MorphismProperty.of_isPullback (IsPullback.of_hasPullback G.hom p').flip ‹_›
  have hV : IsAffineOpen V := hU.preimage π
  have hw₁V : w₁ ∈ V := hw₁U; have hw₂V : w₂ ∈ V := by change π w₂ ∈ U; rw [← hπ]; exact hw₁U
  let _ := G.hom.sectionsAlgebra U; let _ := G'.hom.sectionsAlgebra V
  let e := sectionsBaseChangeEquiv k k' G hU
  let incR : Γ(G.left, U) →ₐ[k] k' ⊗[k] Γ(G.left, U) := Algebra.TensorProduct.includeRight
  let 𝔭₁ := (hV.primeIdealOf ⟨w₁, hw₁V⟩).comap e.toRingHom
  let 𝔭₂ := (hV.primeIdealOf ⟨w₂, hw₂V⟩).comap e.toRingHom
  have he_inc : e.toRingHom.comp incR.toRingHom = (π.appLE U V le_rfl).hom := by
    ext r; change e (1 ⊗ₜ[k] r) = (π.appLE U V le_rfl).hom r; rw [sectionsBaseChangeEquiv_tmul, map_one, one_mul]
  have hcomap : 𝔭₁.asIdeal.comap incR.toRingHom = 𝔭₂.asIdeal.comap incR.toRingHom := by
    dsimp only [𝔭₁, 𝔭₂]
    rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal, Ideal.comap_comap,
      Ideal.comap_comap, he_inc, ← PrimeSpectrum.comap_asIdeal, ← PrimeSpectrum.comap_asIdeal,
      IsAffineOpen.comap_primeIdealOf_appLE U hU V hV le_rfl hw₁V,
      IsAffineOpen.comap_primeIdealOf_appLE U hU V hV le_rfl hw₂V]
    congr 2; exact Subtype.ext hπ
  obtain ⟨τ, hτ⟩ := prime_galois_orbit_eq k k' Γ(G.left, U) 𝔭₁ 𝔭₂ hcomap
  let sτ := Spec.map (CommRingCat.ofHom τ.toRingHom)
  have hsτ : sτ ≫ p' = p' := by dsimp only [sτ, p']; rw [← Spec.map_comp]; congr 1; ext x; exact τ.commutes x
  let gτ : G'.left ⟶ G'.left := pullback.lift π (G'.hom ≫ sτ) (by rw [Category.assoc, hsτ, pullback.condition]; rfl)
  have hgτ_fst : gτ ≫ π = π := pullback.lift_fst _ _ _; have hgτ_snd : gτ ≫ G'.hom = G'.hom ≫ sτ := pullback.lift_snd _ _ _
  refine ⟨τ, ?_⟩
  have hgw₁V : gτ w₁ ∈ V := by change π (gτ w₁) ∈ U; rw [← Scheme.Hom.comp_apply, hgτ_fst]; exact hw₁V
  have hcomp_app : e.toRingHom.comp (Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k Γ(G.left, U))).toRingHom =
      (gτ.appLE V V (by rw [← Scheme.Hom.comp_preimage, hgτ_fst])).hom.comp e.toRingHom :=
    RingHom.ext fun x ↦ (appLE_sectionsBaseChangeEquiv k G τ.toAlgHom hU gτ hgτ_fst hgτ_snd x).symm
  have he_inj : Function.Injective (PrimeSpectrum.comap e.toRingHom) := fun P Q h ↦ by
    have h' := congrArg (PrimeSpectrum.comap e.symm.toRingHom) h
    rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply,
      show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from RingHom.ext e.apply_symm_apply] at h'
    change P = Q at h'; exact h'
  have hideal : hV.primeIdealOf ⟨gτ w₁, hgw₁V⟩ = hV.primeIdealOf ⟨w₂, hw₂V⟩ := by
    apply he_inj
    change (hV.primeIdealOf ⟨gτ w₁, hgw₁V⟩).comap e.toRingHom = 𝔭₂
    rw [← IsAffineOpen.comap_primeIdealOf_appLE V hV V hV
        (by rw [← Scheme.Hom.comp_preimage, hgτ_fst]) hw₁V,
      ← PrimeSpectrum.comap_comp_apply, ← hcomp_app, PrimeSpectrum.comap_comp_apply]
    exact hτ
  exact congrArg Subtype.val ((ConcreteCategory.bijective_of_isIso hV.isoSpec.hom.base).1 hideal)

end Helpers

section DescentAutomorphisms

private def gAut {k L : Type} [Field k] [Field L] [Algebra k L]
    (G : Over (Spec (.of k))) (σ : L ≃ₐ[k] L) :
    let pL := Spec.map (CommRingCat.ofHom (algebraMap k L))
    ((Over.pullback pL).obj G).left ⟶ ((Over.pullback pL).obj G).left :=
  let pL := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let G_L := (Over.pullback pL).obj G
  pullback.lift (pullback.fst G.hom pL) (G_L.hom ≫ Spec.map (CommRingCat.ofHom σ.toRingHom))
    (by rw [Category.assoc, ← Spec.map_comp,
      show CommRingCat.ofHom (algebraMap k L) ≫ CommRingCat.ofHom σ.toRingHom =
        CommRingCat.ofHom (algebraMap k L) from by ext x; exact σ.commutes x,
      pullback.condition]; rfl)

private lemma gAut_fst {k L : Type} [Field k] [Field L] [Algebra k L]
    (G : Over (Spec (.of k))) (σ : L ≃ₐ[k] L) :
    let pL := Spec.map (CommRingCat.ofHom (algebraMap k L))
    gAut G σ ≫ pullback.fst G.hom pL = pullback.fst G.hom pL :=
  pullback.lift_fst _ _ _

private lemma gAut_snd {k L : Type} [Field k] [Field L] [Algebra k L]
    (G : Over (Spec (.of k))) (σ : L ≃ₐ[k] L) :
    let pL := Spec.map (CommRingCat.ofHom (algebraMap k L))
    gAut G σ ≫ ((Over.pullback pL).obj G).hom =
      ((Over.pullback pL).obj G).hom ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) :=
  pullback.lift_snd _ _ _

private def bAut {k K : Type} [Field k] [Field K] [Algebra k K]
    (B_K : Over (Spec (.of K)))
    (DB : TauCeti.DescentDatum (Spec.map (CommRingCat.ofHom (algebraMap k K))) B_K)
    (σ : K ≃ₐ[k] K) : B_K.left ⟶ B_K.left :=
  let sσ := Spec.map (CommRingCat.ofHom σ.toRingHom)
  have hs : sσ ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    rw [← Spec.map_comp]; congr 1; ext x; exact σ.commutes x
  pullback.lift (B_K.hom ≫ sσ) (𝟙 B_K.left) (by rw [Category.assoc, hs, Category.id_comp]) ≫ DB.act

private lemma bAut_hom {k K : Type} [Field k] [Field K] [Algebra k K]
    (B_K : Over (Spec (.of K)))
    (DB : TauCeti.DescentDatum (Spec.map (CommRingCat.ofHom (algebraMap k K))) B_K)
    (σ : K ≃ₐ[k] K) :
    bAut B_K DB σ ≫ B_K.hom = B_K.hom ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
  dsimp only [bAut]; rw [Category.assoc, DB.act_hom, pullback.lift_fst]

private lemma bAut_comp_inv {k K : Type} [Field k] [Field K] [Algebra k K]
    (B_K : Over (Spec (.of K)))
    (DB : TauCeti.DescentDatum (Spec.map (CommRingCat.ofHom (algebraMap k K))) B_K)
    (σ : K ≃ₐ[k] K) :
    bAut B_K DB σ ≫ bAut B_K DB σ.symm = 𝟙 B_K.left := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let sσ := Spec.map (CommRingCat.ofHom σ.toRingHom)
  let sσ' := Spec.map (CommRingCat.ofHom σ.symm.toRingHom)
  have hs : sσ ≫ p = p := by rw [← Spec.map_comp]; congr 1; ext x; exact σ.commutes x
  have hs' : sσ' ≫ p = p := by rw [← Spec.map_comp]; congr 1; ext x; exact σ.symm.commutes x
  have hss' : sσ ≫ sσ' = 𝟙 (Spec (.of K)) := by
    rw [← Spec.map_comp]; exact Spec.map_id _ ▸ congrArg Spec.map (by ext x; simp)
  have hlift : bAut B_K DB σ ≫ pullback.lift (B_K.hom ≫ sσ') (𝟙 B_K.left)
      (by rw [Category.assoc, hs', Category.id_comp]) =
      pullback.lift B_K.hom (bAut B_K DB σ) (by
        rw [← Category.assoc (bAut B_K DB σ), bAut_hom, Category.assoc, hs]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc, bAut_hom,
        Category.assoc, hss', Category.comp_id]
    · simp
  let φ : B_K.left ⟶ pullback p (pullback.fst p (B_K.hom ≫ p) ≫ p) :=
    pullback.lift B_K.hom (pullback.lift (B_K.hom ≫ sσ) (𝟙 B_K.left)
        (by rw [Category.assoc, hs, Category.id_comp]))
      (by rw [← Category.assoc, pullback.lift_fst, Category.assoc, hs])
  have hφ₁ : φ ≫ pullback.lift (pullback.fst p (pullback.fst p (B_K.hom ≫ p) ≫ p))
      (pullback.snd p (pullback.fst p (B_K.hom ≫ p) ≫ p) ≫ DB.act)
      (by rw [Category.assoc, DB.act_hom_assoc]; exact pullback.condition) =
      pullback.lift B_K.hom (bAut B_K DB σ)
        (by rw [← Category.assoc (bAut B_K DB σ), bAut_hom, Category.assoc, hs]) := by
    apply pullback.hom_ext
    · simp [φ]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, pullback.lift_snd]; rfl
  have hφ₂ : φ ≫ pullback.lift (pullback.fst p (pullback.fst p (B_K.hom ≫ p) ≫ p))
      (pullback.snd p (pullback.fst p (B_K.hom ≫ p) ≫ p) ≫ pullback.snd p (B_K.hom ≫ p))
      (by rw [Category.assoc, ← pullback.condition (f := p) (g := B_K.hom ≫ p)]; exact pullback.condition) =
      pullback.lift B_K.hom (𝟙 B_K.left) (Category.id_comp (B_K.hom ≫ p)).symm := by
    apply pullback.hom_ext
    · simp [φ]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd]; simp
  rw [show bAut B_K DB σ.symm = pullback.lift (B_K.hom ≫ sσ') (𝟙 B_K.left)
        (by rw [Category.assoc, hs', Category.id_comp]) ≫ DB.act from rfl,
    ← Category.assoc, hlift, ← hφ₁, Category.assoc, DB.act_assoc, ← Category.assoc, hφ₂,
    DB.lift_act]

private lemma gAut_comp_q {k K : Type} [Field k] [Field K] [Algebra k K]
    (G : Over (Spec (.of k))) (B_K : Over (Spec (.of K)))
    (DB : TauCeti.DescentDatum (Spec.map (CommRingCat.ofHom (algebraMap k K))) B_K)
    (q_K : TauCeti.DescentDatum.Hom
      (TauCeti.DescentDatum.baseChange (Spec.map (CommRingCat.ofHom (algebraMap k K))) G) DB)
    (σ : K ≃ₐ[k] K) :
    gAut G σ ≫ q_K.hom.left = q_K.hom.left ≫ bAut B_K DB σ := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let G_K := (Over.pullback p).obj G
  let sσ := Spec.map (CommRingCat.ofHom σ.toRingHom)
  have hs : sσ ≫ p = p := by rw [← Spec.map_comp]; congr 1; ext x; exact σ.commutes x
  have hg : gAut G σ = pullback.lift (G_K.hom ≫ sσ) (𝟙 G_K.left)
      (by rw [Category.assoc, hs, Category.id_comp]) ≫
      (TauCeti.DescentDatum.baseChange p G).act := by
    apply pullback.hom_ext
    · rw [Category.assoc, TauCeti.DescentDatum.baseChange_act_fst]; simp [gAut, p, G_K]
    · rw [Category.assoc, TauCeti.DescentDatum.baseChange_act_snd]; simp [gAut, p, G_K, sσ]
  have hm : pullback.lift (G_K.hom ≫ sσ) (𝟙 G_K.left) (by rw [Category.assoc, hs, Category.id_comp]) ≫
      pullback.map p (G_K.hom ≫ p) p (B_K.hom ≫ p) (𝟙 _) q_K.hom.left (𝟙 _)
        (by simp) (by dsimp only [G_K, p]; simp) =
      q_K.hom.left ≫ pullback.lift (B_K.hom ≫ sσ) (𝟙 B_K.left)
        (by rw [Category.assoc, hs, Category.id_comp]) := by
    apply pullback.hom_ext <;> simp [p, G_K, sσ]
  rw [hg, Category.assoc, ← q_K.map_act, ← Category.assoc, hm]; rfl

end DescentAutomorphisms

theorem exists_isStable_isAffine_open_of_quotient_descent
    (k : Type) [Field k] [PerfectField k]
    (G : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    (B_K : Over (Spec (CommRingCat.of (AlgebraicClosure k))))
    [IsSeparated B_K.hom] [QuasiCompact B_K.hom]
    (DB : TauCeti.DescentDatum (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) B_K)
    (q_K : TauCeti.DescentDatum.Hom
      (TauCeti.DescentDatum.baseChange (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) G) DB)
    [Surjective q_K.hom.left]
    (hfin : ∀ S : Set B_K.left, S.Finite → ∃ V : B_K.left.Opens, IsAffineOpen V ∧ S ⊆ (V : Set B_K.left)) :
    ∀ y : B_K.left, ∃ V' : B_K.left.Opens, y ∈ V' ∧ DB.IsStable V' ∧ IsAffine V'.toScheme := by
  intro y
  let K := AlgebraicClosure k; let p := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let G_K := (Over.pullback p).obj G; let p_G : G_K.left ⟶ G.left := pullback.fst G.hom p
  have : CompactSpace B_K.left := QuasiCompact.compactSpace_of_compactSpace B_K.hom
  have : QuasiCompact G_K.hom := inferInstanceAs (QuasiCompact (pullback.snd G.hom p))
  have : CompactSpace G_K.left := QuasiCompact.compactSpace_of_compactSpace G_K.hom
  obtain ⟨y₀, hy₀_cl, hy₀_closed⟩ := exists_isClosed_singleton_mem (closure {y}) isClosed_closure ⟨y, subset_closure rfl⟩
  obtain ⟨x₀₀, hx₀₀⟩ := q_K.hom.left.surjective y₀
  obtain ⟨x₀, hx₀_pre, hx₀_closed⟩ := exists_isClosed_singleton_mem (q_K.hom.left ⁻¹' {y₀})
    (hy₀_closed.preimage q_K.hom.left.continuous) ⟨x₀₀, hx₀₀⟩
  let z := p_G x₀
  have : Algebra.IsIntegral k K := Algebra.IsAlgebraic.isIntegral
  have : IsIntegralHom p := IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have : IsIntegralHom p_G := inferInstance
  have hz_closed : IsClosed ({z} : Set G.left) := by
    rw [← Set.image_singleton]; exact p_G.isClosedMap _ hx₀_closed
  have hfib_fin : (p_G ⁻¹' {z}).Finite := finite_pullback_fst_preimage_of_isClosed k G z hz_closed
  obtain ⟨V, hV_aff, hV_sub⟩ := hfin (q_K.hom.left '' (p_G ⁻¹' {z})) (hfib_fin.image _)
  let W : G_K.left.Opens := q_K.hom.left ⁻¹ᵁ V
  have hfib_W : p_G ⁻¹' {z} ⊆ (W : Set G_K.left) := fun w hw ↦ hV_sub ⟨w, hw, rfl⟩
  obtain ⟨k', W', hW_pre⟩ := exists_finiteGaloisIntermediateField_open_preimage k G W
  let p' := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let q' := Spec.map (CommRingCat.ofHom (algebraMap k' K))
  let G' := (Over.pullback p').obj G; let π : G'.left ⟶ G.left := pullback.fst G.hom p'
  let π_K : G_K.left ⟶ G'.left := pullback.lift p_G (G_K.hom ≫ q')
    (by rw [pullback.condition, Category.assoc, ← Spec.map_comp]; rfl)
  have hπK_fst : π_K ≫ π = p_G := pullback.lift_fst _ _ _
  have : FiniteDimensional k k' := inferInstance
  have : RingHom.Finite (CommRingCat.ofHom (algebraMap k k')).hom := RingHom.finite_algebraMap.mpr inferInstance
  have : IsFinite p' := (IsFinite.SpecMap_iff _).mpr this; have : IsFinite π := inferInstance
  let W₀ : G.left.Opens := ⟨(π '' (W'ᶜ : Set G'.left))ᶜ, (π.isClosedMap _ W'.isOpen.isClosed_compl).isOpen_compl⟩
  have hpb_πK : IsPullback π_K G_K.hom G'.hom q' := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback G.hom p')
    rw [hπK_fst, show q' ≫ p' = p by dsimp only [q', p', p]; rw [← Spec.map_comp]; rfl]
    exact IsPullback.of_hasPullback G.hom p
  have hπK_surj : Surjective π_K := MorphismProperty.of_isPullback hpb_πK.flip
    ⟨fun _ ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  have hz_W₀ : z ∈ W₀ := by
    rintro ⟨w', hw', hπw'⟩; obtain ⟨w, hw⟩ := hπK_surj.surj w'
    have hwW : w ∈ W := hfib_W (by change p_G w = z; rw [← hπK_fst, Scheme.Hom.comp_apply, hw, hπw'])
    rw [hW_pre, Scheme.Hom.mem_preimage, hw] at hwW; exact hw' hwW
  have : IsGalois k K := {}; have : Finite (k' ≃ₐ[k] k') := inferInstance
  let σ (τ : k' ≃ₐ[k] k') : K ≃ₐ[k] K := τ.liftNormal K
  let V' : B_K.left.Opens := ⨅ τ : k' ≃ₐ[k] k', bAut B_K DB (σ τ) ⁻¹ᵁ V
  have hV'_pre : q_K.hom.left ⁻¹ᵁ V' = p_G ⁻¹ᵁ W₀ := by
    ext x
    have hq_comm (τ : k' ≃ₐ[k] k') : gAut G (σ τ) ≫ π_K = π_K ≫ gAut G τ := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, gAut_fst G τ, hπK_fst]
        exact gAut_fst G (σ τ)
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, gAut_snd, Category.assoc,
          Category.assoc, show pullback.snd G.hom p' = G'.hom from rfl, gAut_snd,
          ← Category.assoc π_K, show π_K ≫ G'.hom = G_K.hom ≫ q' from pullback.lift_snd _ _ _,
          Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
        congr 2; ext a; exact AlgEquiv.liftNormal_commutes τ K a
    have hg_mem (τ : k' ≃ₐ[k] k') :
        bAut B_K DB (σ τ) (q_K.hom.left x) ∈ V ↔ gAut G τ (π_K x) ∈ W' := by
      rw [← Scheme.Hom.comp_apply, ← gAut_comp_q, Scheme.Hom.comp_apply]
      change gAut G (σ τ) x ∈ W ↔ _
      rw [hW_pre, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hq_comm, Scheme.Hom.comp_apply]
    change q_K.hom.left x ∈ V' ↔ p_G x ∈ W₀
    rw [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
    simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage, hg_mem]
    constructor
    · rintro hx ⟨w', hw', hπw'⟩
      have hπ_same : π (π_K x) = π w' := by
        rw [← Scheme.Hom.comp_apply, hπK_fst, hπw']
      obtain ⟨τ, rfl⟩ := galois_orbit_transitive_on_fiber k k' G (π_K x) w' hπ_same
      exact hw' (hx τ)
    · intro hxW₀ τ
      have hπ_eq : π (gAut G τ (π_K x)) = p_G x := by
        rw [← Scheme.Hom.comp_apply, show gAut G τ ≫ π = π from pullback.lift_fst _ _ _,
          ← Scheme.Hom.comp_apply, hπK_fst]
      by_contra hw'
      exact hxW₀ ⟨gAut G τ (π_K x), hw', hπ_eq⟩
  have hy₀_V' : y₀ ∈ V' := by
    have hx₀_W₀ : x₀ ∈ p_G ⁻¹ᵁ W₀ := hz_W₀
    rw [← hV'_pre, Scheme.Hom.mem_preimage, show q_K.hom.left x₀ = y₀ from hx₀_pre] at hx₀_W₀
    exact hx₀_W₀
  have hy_V' : y ∈ V' := by
    obtain ⟨u, hu_V', hu_s⟩ := mem_closure_iff.mp hy₀_cl V' V'.isOpen hy₀_V'
    rw [Set.mem_singleton_iff.mp hu_s] at hu_V'; exact hu_V'
  have : IsSeparated (terminal.from (Spec (.of K))) := inferInstance
  have : IsSeparated (terminal.from B_K.left) := by
    rw [Subsingleton.elim (terminal.from B_K.left) (B_K.hom ≫ terminal.from (Spec (.of K)))]
    infer_instance
  have : IsAffineHom (pullback.diagonal (terminal.from B_K.left)) := inferInstance
  have hV'_aff : IsAffineOpen V' := IsAffineOpen.iInf fun τ ↦ by
    have hinv : IsIso (bAut B_K DB (σ τ)) :=
      ⟨⟨bAut B_K DB (σ τ).symm, bAut_comp_inv _ _ _, bAut_comp_inv _ _ _⟩⟩
    exact hV_aff.preimage _
  have hV'_stab : DB.IsStable V' := by
    have hG_stab : (TauCeti.DescentDatum.baseChange p G).IsStable (q_K.hom.left ⁻¹ᵁ V') := by
      rw [hV'_pre]; exact TauCeti.DescentDatum.isStable_baseChange_preimage p G W₀
    let mq : pullback p (G_K.hom ≫ p) ⟶ pullback p (B_K.hom ≫ p) :=
      pullback.map p (G_K.hom ≫ p) p (B_K.hom ≫ p) (𝟙 _) q_K.hom.left (𝟙 _) (by simp)
        (by dsimp only [G_K, p]; simp)
    have hpb_mq : IsPullback mq (pullback.snd p (G_K.hom ≫ p)) (pullback.snd p (B_K.hom ≫ p)) q_K.hom.left := by
      refine IsPullback.of_right ?_ (by simp [mq]) (IsPullback.of_hasPullback p (B_K.hom ≫ p))
      simpa [mq, G_K, p, K] using IsPullback.of_hasPullback p (G_K.hom ≫ p)
    have hmq_surj : Surjective mq := MorphismProperty.of_isPullback hpb_mq.flip ‹_›
    refine TauCeti.DescentDatum.isStable_iff.mpr fun w ↦ ?_
    obtain ⟨u, rfl⟩ := hmq_surj.surj w
    have h1 : DB.act (mq u) = q_K.hom.left ((TauCeti.DescentDatum.baseChange p G).act u) := by
      rw [← Scheme.Hom.comp_apply, q_K.map_act, Scheme.Hom.comp_apply]
    have h2 : pullback.snd p (B_K.hom ≫ p) (mq u) =
        q_K.hom.left (pullback.snd p (G_K.hom ≫ p) u) := by
      rw [← Scheme.Hom.comp_apply, show mq ≫ pullback.snd p (B_K.hom ≫ p) =
          pullback.snd p (G_K.hom ≫ p) ≫ q_K.hom.left by simp [mq], Scheme.Hom.comp_apply]
    change DB.act (mq u) ∈ V' ↔ pullback.snd p (B_K.hom ≫ p) (mq u) ∈ V'
    rw [h1, h2]
    exact TauCeti.DescentDatum.isStable_iff.mp hG_stab u
  exact ⟨V', hy_V', hV'_stab, hV'_aff⟩

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
