module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PushforwardExact
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetExact
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# Acyclic Resolutions: Alternating Rank and Determinant Identities

For a quasi-compact quasi-separated morphism `f : X ⟶ Y` and a bounded exact complex
`0 → K_d → K_{d-1} → ⋯ → K_0 → 0` (`1 ≤ d`) of quasicoherent sheaves on `X` whose terms are
`f_*`-acyclic (`R^q f_* K_p = 0` for `q > 0`) with finite locally free pushforwards `E_p ≅ f_* K_p`
of constant rank `r p`:
1. `∑_{p=0}^d (-1)^p (E_p).rank x = 0` at every `x : Y`, and
2. `∏_{p=0}^d (det E_p)^{(-1)^p} = 1` in `LineBundleClass Y`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

private def resCycles {X : Scheme.{0}} (K : ℕ → X.Modules) (diff : ∀ p, K (p + 1) ⟶ K p) :
    ℕ → X.Modules
  | 0 => K 0
  | p + 1 => kernel (diff p)

private lemma isQuasicoherent_resCycles {X : Scheme.{0}} (K : ℕ → X.Modules)
    (hqc : ∀ p, (K p).IsQuasicoherent) (diff : ∀ p, K (p + 1) ⟶ K p) (p : ℕ) :
    (resCycles K diff p).IsQuasicoherent := by
  cases p with
  | zero => exact hqc 0
  | succ p =>
    have := hqc (p + 1); have := hqc p
    exact Scheme.Modules.isQuasicoherent_kernel (diff p)

private lemma shortExact_resCycles {X : Scheme.{0}} (K : ℕ → X.Modules)
    (diff : ∀ p, K (p + 1) ⟶ K p)
    (hcomp : ∀ p, diff (p + 1) ≫ diff p = 0)
    (hexact : ∀ p, (ShortComplex.mk (diff (p + 1)) (diff p) (hcomp p)).Exact)
    (hepi : Epi (diff 0)) (p : ℕ) :
    ∃ (q : K (p + 1) ⟶ resCycles K diff p) (w : kernel.ι (diff p) ≫ q = 0),
      (ShortComplex.mk (kernel.ι (diff p)) q w).ShortExact := by
  cases p with
  | zero =>
    refine ⟨diff 0, kernel.condition _, ?_⟩
    exact { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel (diff 0)),
            mono_f := inferInstance, epi_g := hepi }
  | succ p =>
    let SC := ShortComplex.mk (diff (p + 1)) (diff p) (hcomp p)
    let q : K (p + 2) ⟶ kernel (diff p) := kernel.lift (diff p) (diff (p + 1)) (hcomp p)
    have hq_comp : q ≫ kernel.ι (diff p) = diff (p + 1) := kernel.lift_ι _ _ _
    have hw : kernel.ι (diff (p + 1)) ≫ q = 0 := by
      rw [← cancel_mono (kernel.ι (diff p)), Category.assoc, hq_comp, zero_comp, kernel.condition]
    have hker : IsLimit (KernelFork.ofι (kernel.ι (diff (p + 1))) hw) :=
      KernelFork.IsLimit.ofι _ _
        (fun {W} u hu ↦ kernel.lift (diff (p + 1)) u (by
          rw [← hq_comp, ← Category.assoc, hu, zero_comp]))
        (fun {W} u hu ↦ kernel.lift_ι _ _ _)
        (fun {W} u hu m hm ↦ by
          rw [← cancel_mono (kernel.ι (diff (p + 1))), hm, kernel.lift_ι])
    have hepi_q : Epi q := by
      have h1 : Epi SC.toCycles := (hexact p).epi_toCycles
      have hfac : SC.toCycles ≫ (SC.cyclesIsoKernel).hom = q := by
        rw [← cancel_mono (kernel.ι (diff p)), Category.assoc,
          ShortComplex.cyclesIsoKernel_hom, kernel.lift_ι, ShortComplex.toCycles_i, hq_comp]
      rw [← hfac]; exact epi_comp _ _
    exact ⟨q, hw, { exact := ShortComplex.exact_of_f_is_kernel _ hker,
                    mono_f := inferInstance, epi_g := hepi_q }⟩

/-- **Alternating rank and determinant identity for a bounded acyclic resolution:**
given an exact complex `0 → K_d → K_{d-1} → ⋯ → K_0 → 0` (`1 ≤ d`) of quasicoherent sheaves on `X`
whose terms are `f_*`-acyclic (`R^q f_* K_p = 0` for `q > 0`) with finite locally free pushforwards
`E_p ≅ f_* K_p` of constant rank `r p`, we have:
1. `∑_{p=0}^d (-1)^p (E_p).rank x = 0` at every `x : Y`, and
2. `∏_{p=0}^d (det E_p)^{(-1)^p} = 1` in `LineBundleClass Y`. -/
theorem det_and_rank_alt_sum_of_acyclic_resolution
    {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    {d : ℕ} (hd : 1 ≤ d) (K : ℕ → X.Modules) (hqc : ∀ p, (K p).IsQuasicoherent)
    (diff : ∀ p, K (p + 1) ⟶ K p)
    (hcomp : ∀ p, diff (p + 1) ≫ diff p = 0)
    (hexact : ∀ p, (ShortComplex.mk (diff (p + 1)) (diff p) (hcomp p)).Exact)
    (hepi : Epi (diff 0)) (hmono : Mono (diff (d - 1)))
    (hacyc : ∀ p ≤ d, ∀ q > 0, IsZero ((f.higherDirectImage q).obj (K p)))
    (E : ℕ → FiniteLocallyFreeSheaf Y)
    (eE : ∀ p ≤ d, (Scheme.Modules.pushforward f).obj (K p) ≅ (E p).obj)
    (r : ℕ → ℕ) (hr : ∀ p ≤ d, ∀ x : Y, (E p).rank x = r p) :
    (∀ x : Y, ∑ p ∈ Finset.range (d + 1), (-1 : ℤ) ^ p * ((E p).rank x : ℤ) = 0) ∧
      ∏ p ∈ Finset.range (d + 1),
        (LineBundleClass.mk (FiniteLocallyFreeSheaf.det (E p))) ^ ((-1 : ℤ) ^ p) = 1 := by
  let Z := resCycles K diff
  have hZ_qc : ∀ p, (Z p).IsQuasicoherent := isQuasicoherent_resCycles K hqc diff
  have hZd_zero : IsZero (Z d) := by
    have hd_eq : d = (d - 1) + 1 := by omega
    rw [hd_eq]
    change IsZero (kernel (diff (d - 1)))
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (kernel.ι (diff (d - 1))),
      Category.id_comp, zero_comp, ← cancel_mono (diff (d - 1)), kernel.condition, zero_comp]
  -- Descending induction: `R^q f_* (Z p) = 0` for all `p ≤ d` and `q > 0`.
  have hZ_acyc : ∀ p ≤ d, ∀ q > 0, IsZero ((f.higherDirectImage q).obj (Z p)) := by
    intro p hp
    have hdesc : ∀ t ≤ d, ∀ q > 0, IsZero ((f.higherDirectImage q).obj (Z (d - t))) := by
      intro t
      induction t with
      | zero =>
        intro _ q _
        rw [Nat.sub_zero]
        exact (f.higherDirectImage q).map_isZero hZd_zero
      | succ t ih =>
        intro ht q hq
        have hstep : d - (t + 1) + 1 = d - t := by omega
        obtain ⟨qmap, hw, hSE⟩ := shortExact_resCycles K diff hcomp hexact hepi (d - (t + 1))
        have := hZ_qc (d - (t + 1) + 1)
        have := hqc (d - (t + 1) + 1)
        have := hZ_qc (d - (t + 1))
        have h1 : IsZero ((f.higherDirectImage (q + 1)).obj (kernel (diff (d - (t + 1))))) := by
          change IsZero ((f.higherDirectImage (q + 1)).obj (Z (d - (t + 1) + 1)))
          rw [hstep]
          exact ih (by omega) (q + 1) (by omega)
        exact isZero_higherDirectImage_X₃_of_shortExact f hSE
          (hacyc (d - (t + 1) + 1) (by omega) q hq) h1
    simpa only [Nat.sub_sub_self hp] using hdesc (d - p) (Nat.sub_le d p)
  -- Pushforward of `0 → Z(p+1) → K(p+1) → Z(p) → 0` is short exact for `p < d`.
  have hpf_SE (p : ℕ) (hp : p < d) :
      ∃ (g : (Scheme.Modules.pushforward f).obj (K (p + 1)) ⟶
            (Scheme.Modules.pushforward f).obj (Z p))
        (w : (Scheme.Modules.pushforward f).map (kernel.ι (diff p)) ≫ g = 0),
        (ShortComplex.mk ((Scheme.Modules.pushforward f).map (kernel.ι (diff p))) g w).ShortExact := by
    obtain ⟨qmap, hw, hSE⟩ := shortExact_resCycles K diff hcomp hexact hepi p
    have := hZ_qc (p + 1); have := hqc (p + 1); have := hZ_qc p
    have h1 := hZ_acyc (p + 1) (by omega) 1 Nat.one_pos
    have hpf := shortExact_pushforward_of_isZero_higherDirectImage_one f hSE h1
    refine ⟨(Scheme.Modules.pushforward f).map qmap, ?_, ?_⟩
    · rw [← Functor.map_comp, hw]
      have : (Scheme.Modules.pushforward f).Additive :=
        (Scheme.Modules.pushforward f).additive_of_preserves_binary_products
      exact Functor.map_zero _ _ _
    · exact hpf
  -- Handle `IsEmpty Y` vs `Nonempty Y`.
  rcases isEmpty_or_nonempty Y with hEmpty | hNE
  · refine ⟨fun x ↦ isEmptyElim x, ?_⟩
    have htriv (L : InvertibleSheaf Y) : LineBundleClass.mk L = 1 := by
      rw [← LineBundleClass.mk_trivial]
      refine LineBundleClass.mk_eq_mk_iff.mpr ⟨{ hom := 0, inv := 0, hom_inv_id := ?_, inv_hom_id := ?_ }⟩
      all_goals
        refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
        have : IsEmpty U := ⟨fun y ↦ isEmptyElim y.1⟩
        ext s; exact Scheme.Modules.section_ext_of_isEmpty _ _
    refine Finset.prod_eq_one fun p _ ↦ ?_
    rw [htriv, one_zpow]
  obtain ⟨x₀⟩ := hNE
  -- Ascending induction `k = 0 .. d`.
  have hAsc : ∀ k (hk : k ≤ d),
      ∃ (hZ : Scheme.Modules.isFiniteLocallyFree Y ((Scheme.Modules.pushforward f).obj (Z k)))
        (rZ : ℕ),
        (∀ x : Y, FiniteLocallyFreeSheaf.rank ⟨_, hZ⟩ x = rZ) ∧
        (∑ p ∈ Finset.range (k + 1), (-1 : ℤ) ^ p * (r p : ℤ) = (-1 : ℤ) ^ k * (rZ : ℤ)) ∧
        (∏ p ∈ Finset.range (k + 1),
          (LineBundleClass.mk (FiniteLocallyFreeSheaf.det (E p))) ^ ((-1 : ℤ) ^ p) =
          (LineBundleClass.mk (FiniteLocallyFreeSheaf.det
            (⟨_, hZ⟩ : FiniteLocallyFreeSheaf Y))) ^ ((-1 : ℤ) ^ k)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : Scheme.Modules.isFiniteLocallyFree Y ((Scheme.Modules.pushforward f).obj (Z 0)) :=
        (Scheme.Modules.isFiniteLocallyFree Y).prop_of_iso (eE 0 hk).symm (E 0).property
      let Z0 : FiniteLocallyFreeSheaf Y := ⟨_, h0⟩
      refine ⟨h0, r 0, fun x ↦ ?_, by simp, ?_⟩
      · exact (DFunLike.congr_fun
          (FiniteLocallyFreeSheaf.rank_eq_of_iso (E := Z0) (F := E 0) (eE 0 hk)) x).trans
          (hr 0 hk x)
      · rw [Finset.prod_range_one, pow_zero, zpow_one, zpow_one]
        let eDet : FiniteLocallyFreeSheaf.det (E 0) ≅ FiniteLocallyFreeSheaf.det Z0 :=
          eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _).symm ≪≫
            (FiniteLocallyFreeSheaf.determinantCore Y).mapIso
              (Core.isoMk (ObjectProperty.isoMk _ (eE 0 hk).symm)) ≪≫
            eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _)
        exact LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible Y).ι.mapIso eDet⟩
    | succ k ih =>
      intro hk
      obtain ⟨hZk, rZk, hrZk, hsumk, hprodk⟩ := ih (by omega)
      let Zk : FiniteLocallyFreeSheaf Y := ⟨_, hZk⟩
      obtain ⟨g, hw, hSE⟩ := hpf_SE k (by omega)
      have hqc_k1 : (kernel (diff k)).IsQuasicoherent := hZ_qc (k + 1)
      have : ((Scheme.Modules.pushforward f).obj (kernel (diff k))).IsQuasicoherent :=
        Scheme.Modules.isQuasicoherent_pushforward (kernel (diff k)) f
      obtain ⟨hZk1, hrk_add⟩ := isFiniteLocallyFree_of_shortExact_left hSE (E (k + 1)) Zk
        (eE (k + 1) hk) (Iso.refl _)
      have hZk1' : Scheme.Modules.isFiniteLocallyFree Y
          ((Scheme.Modules.pushforward f).obj (Z (k + 1))) := hZk1
      let Zk1 : FiniteLocallyFreeSheaf Y := ⟨_, hZk1'⟩
      have hle : rZk ≤ r (k + 1) := by
        have h : Zk1.rank x₀ + Zk.rank x₀ = (E (k + 1)).rank x₀ := hrk_add x₀
        rw [hrZk x₀, hr (k + 1) hk x₀] at h; omega
      have hrZk1 : ∀ x : Y, Zk1.rank x = r (k + 1) - rZk := fun x ↦ by
        have h : Zk1.rank x + Zk.rank x = (E (k + 1)).rank x := hrk_add x
        rw [hrZk x, hr (k + 1) hk x] at h; omega
      have hSE_flf : (ShortComplex.mk
            ((Scheme.Modules.pushforward f).map (kernel.ι (diff k)) ≫ (eE (k + 1) hk).hom)
            ((eE (k + 1) hk).inv ≫ g)
            (by rw [Category.assoc, Iso.hom_inv_id_assoc, hw])).ShortExact := by
        let eSC : ShortComplex.mk ((Scheme.Modules.pushforward f).map (kernel.ι (diff k))) g hw ≅
            ShortComplex.mk
              ((Scheme.Modules.pushforward f).map (kernel.ι (diff k)) ≫ (eE (k + 1) hk).hom)
              ((eE (k + 1) hk).inv ≫ g) (by rw [Category.assoc, Iso.hom_inv_id_assoc, hw]) :=
          ShortComplex.isoMk (Iso.refl _) (eE (k + 1) hk) (Iso.refl _) (by simp) (by simp)
        exact ShortComplex.shortExact_of_iso eSC hSE
      have hdet_step := det_shortExact Zk1 (E (k + 1)) Zk hrZk1 hrZk
        (fun x ↦ by rw [hr (k + 1) hk x]; omega) hSE_flf
      refine ⟨hZk1', r (k + 1) - rZk, hrZk1, ?_, ?_⟩
      · rw [Finset.sum_range_succ, hsumk]
        have hcast : ((r (k + 1) - rZk : ℕ) : ℤ) = (r (k + 1) : ℤ) - (rZk : ℤ) :=
          Nat.cast_sub hle
        rw [hcast, pow_succ]; ring
      · rw [Finset.prod_range_succ, hprodk, hdet_step, mul_zpow,
          show (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) by rw [pow_succ]; ring]
        change LineBundleClass.mk Zk.det ^ (-1 : ℤ) ^ k *
            (LineBundleClass.mk Zk1.det ^ (-(-1 : ℤ) ^ k) *
              LineBundleClass.mk Zk.det ^ (-(-1 : ℤ) ^ k)) =
          LineBundleClass.mk Zk1.det ^ (-(-1 : ℤ) ^ k)
        rw [mul_left_comm, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  obtain ⟨hZd, rZd, hrZd, hsumd, hprodd⟩ := hAsc d le_rfl
  let Zd : FiniteLocallyFreeSheaf Y := ⟨_, hZd⟩
  have hZd_pf_zero : IsZero Zd.obj := (Scheme.Modules.pushforward f).map_isZero hZd_zero
  have hrZd_zero : rZd = 0 := by
    have hsub : Subsingleton (Zd.obj.presheaf.stalk x₀) := by
      refine ⟨fun a b ↦ ?_⟩
      have h0 (v : Zd.obj.presheaf.stalk x₀) : v = 0 := by
        obtain ⟨U, hxU, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq Zd.obj.presheaf v
        have ht : t = 0 := by
          have hid : Scheme.Modules.Hom.app (𝟙 Zd.obj) U = 0 := by
            rw [hZd_pf_zero.eq_of_src (𝟙 Zd.obj) 0]; rfl
          simpa using ConcreteCategory.congr_hom hid t
        rw [ht, map_zero]
      rw [h0 a, h0 b]
    have hrk0 : Zd.rank x₀ = 0 := by
      rw [← Zd.finrank_stalk x₀]
      exact Module.finrank_zero_of_subsingleton
    rw [← hrZd x₀, hrk0]
  have hdet_Zd : LineBundleClass.mk (FiniteLocallyFreeSheaf.det Zd) = 1 := by
    let Zd0 : FiniteLocallyFreeSheaf.FixedRank Y 0 :=
      ⟨Zd, (FiniteLocallyFreeSheaf.isConstantRank_iff Zd 0).mpr (fun x ↦ by rw [hrZd x, hrZd_zero])⟩
    let hdet : FiniteLocallyFreeSheaf.det Zd ≅ InvertibleSheaf.trivial Y :=
      FiniteLocallyFreeSheaf.detIsoDeterminant Zd0 ≪≫
        (FiniteLocallyFreeSheaf.determinantZeroIso Y).app Zd0
    rw [← LineBundleClass.mk_trivial]
    exact LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible Y).ι.mapIso hdet⟩
  refine ⟨fun x ↦ ?_, ?_⟩
  · have : ∑ p ∈ Finset.range (d + 1), (-1 : ℤ) ^ p * ((E p).rank x : ℤ) =
        ∑ p ∈ Finset.range (d + 1), (-1 : ℤ) ^ p * (r p : ℤ) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hr p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) x]
    rw [this, hsumd, hrZd_zero]; simp
  · rw [hprodd, hdet_Zd, one_zpow]

/-- Higher direct image vanishes on a finite biproduct of `R^q f_*`-acyclic sheaves. -/
lemma isZero_higherDirectImage_biproduct {X Y : Scheme.{0}} (f : X ⟶ Y) (q : ℕ)
    {ι : Type} [Fintype ι] (G : ι → X.Modules)
    (hG : ∀ i, IsZero ((f.higherDirectImage q).obj (G i))) :
    IsZero ((f.higherDirectImage q).obj (⨁ G)) := by
  let F := f.higherDirectImage q
  have : F.Additive := inferInstance
  let e : F.obj (⨁ G) ≅ ⨁ (fun i ↦ F.obj (G i)) := F.mapBiproduct G
  refine IsZero.of_iso ?_ e
  rw [Limits.IsZero.iff_id_eq_zero]
  apply biproduct.hom_ext'; intro i
  rw [Category.comp_id, comp_zero]
  exact (hG i).eq_of_src _ _

/-- Constant rank of a finite constant biproduct of finite locally free sheaves. -/
lemma rank_biproduct_const {S : Scheme.{0}} {ι : Type} [Fintype ι]
    (E : FiniteLocallyFreeSheaf S) (r : ℕ) (hE : ∀ x : S, E.rank x = r) (x : S) :
    (⨁ (fun _ : ι ↦ E) : FiniteLocallyFreeSheaf S).rank x = Fintype.card ι * r := by
  have hsum : ∀ (α : Type) [Fintype α],
      (⨁ (fun _ : α ↦ E) : FiniteLocallyFreeSheaf S).rank x = Fintype.card α * r := by
    refine Fintype.induction_empty_option (P := fun α _ ↦
      (⨁ (fun _ : α ↦ E) : FiniteLocallyFreeSheaf S).rank x = Fintype.card α * r) ?_ ?_ ?_
    · intro α β _ eqv ih
      let _ : Fintype α := Fintype.ofEquiv β eqv.symm
      let e : (⨁ (fun _ : α ↦ E) : FiniteLocallyFreeSheaf S) ≅
          (⨁ (fun _ : β ↦ E) : FiniteLocallyFreeSheaf S) :=
        biproduct.reindex eqv (fun _ ↦ E)
      have h1 := DFunLike.congr_fun
        (FiniteLocallyFreeSheaf.rank_eq_of_iso ((Scheme.Modules.isFiniteLocallyFree S).ι.mapIso e)) x
      exact h1.symm.trans (ih.trans (by rw [Fintype.card_congr eqv]))
    · simp only [Fintype.card_pempty, zero_mul]
      let Z : FiniteLocallyFreeSheaf S := ⨁ (fun _ : PEmpty ↦ E)
      have hZ : IsZero Z.obj := by
        rw [Limits.IsZero.iff_id_eq_zero]
        have he := (Scheme.Modules.isFiniteLocallyFree S).ι.mapBiproduct (fun _ : PEmpty ↦ E)
        apply (cancel_epi he.inv).mp
        apply biproduct.hom_ext'; intro i; exact i.elim
      have hsub : Subsingleton (Z.obj.presheaf.stalk x) := by
        refine ⟨fun a b ↦ ?_⟩
        have h0 (v : Z.obj.presheaf.stalk x) : v = 0 := by
          obtain ⟨U, hxU, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq Z.obj.presheaf v
          have ht : t = 0 := by
            have hid : Scheme.Modules.Hom.app (𝟙 Z.obj) U = 0 := by
              rw [hZ.eq_of_src (𝟙 Z.obj) 0]; rfl
            simpa using ConcreteCategory.congr_hom hid t
          rw [ht, map_zero]
        rw [h0 a, h0 b]
      rw [← Z.finrank_stalk x]; exact Module.finrank_zero_of_subsingleton
    · intro α _ ih
      let G' : Option α → FiniteLocallyFreeSheaf S := fun _ ↦ E
      let eOpt : (⨁ G') ≅ E ⊞ (⨁ (fun _ : α ↦ E)) :=
        { hom := biprod.lift (biproduct.π G' none) (biproduct.lift fun a ↦ biproduct.π G' (some a))
          inv := biprod.desc (biproduct.ι G' none) (biproduct.desc fun a ↦ biproduct.ι G' (some a))
          hom_inv_id := by
            apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
            rw [Category.comp_id, ← Category.assoc, Category.assoc _ (biprod.lift _ _),
              biprod.lift_desc, Preadditive.comp_add, Preadditive.add_comp]
            cases i with
            | none =>
              have h0 : biproduct.ι G' none ≫ biproduct.lift (fun a ↦ biproduct.π G' (some a)) = 0 := by
                apply biproduct.hom_ext; intro a; simp
              rw [← Category.assoc (biproduct.ι G' none) (biproduct.lift _), h0, zero_comp,
                zero_comp, add_zero, ← Category.assoc, biproduct.ι_π_self, Category.id_comp]
            | some a =>
              have h0 : biproduct.ι G' (some a) ≫ biproduct.π G' none = 0 := by simp
              rw [← Category.assoc (biproduct.ι G' (some a)) (biproduct.π G' none), h0, zero_comp,
                zero_comp, zero_add]
              have h1 : biproduct.ι G' (some a) ≫ biproduct.lift (fun c ↦ biproduct.π G' (some c)) =
                  biproduct.ι (fun _ : α ↦ E) a := by
                apply biproduct.hom_ext; intro c; by_cases hac : a = c
                · subst hac; simp [G']
                · simp [G', hac]
              rw [← Category.assoc (biproduct.ι G' (some a)) (biproduct.lift _), h1,
                biproduct.ι_desc]
          inv_hom_id := by
            apply biprod.hom_ext' <;> apply biprod.hom_ext
            · simp [G']
            · apply biproduct.hom_ext; intro a; simp [G']
            · apply biproduct.hom_ext'; intro a; simp [G']
            · apply biproduct.hom_ext'; intro a; apply biproduct.hom_ext; intro b
              by_cases hab : a = b
              · subst hab; simp [G']
              · simp [G', hab] }
      have h1 := DFunLike.congr_fun
        (FiniteLocallyFreeSheaf.rank_eq_of_iso ((Scheme.Modules.isFiniteLocallyFree S).ι.mapIso eOpt)) x
      rw [h1, FiniteLocallyFreeSheaf.rank_biprod_apply, hE x, ih, Fintype.card_option]
      ring
  exact hsum ι

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
