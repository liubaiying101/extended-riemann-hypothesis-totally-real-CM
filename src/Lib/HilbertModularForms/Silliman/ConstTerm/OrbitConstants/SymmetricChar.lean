module

public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure
public import Lib.NumberTheory.SemistableReduction.WeilPairingThetaBasic
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Normalized `[-1]`-Frame and Mumford 2-Torsion Character `symQuadVal` (`Constants/SymmetricChar`)

For a symmetric line bundle `L` (`L.picClass = L.picClass.pull (-(𝟙 A)).left`) on a complex group
scheme `A` over `Spec ℂ` with `HasConstFunctions A.hom`:
1. `IsSymNormFrame L u`: a frame of `L ⊗ ([-1]^* L)⁻¹` equal to `1` at `0` on diagonal charts.
2. `symQuadVal L h_sym x : ℂ`: value of the normalized frame at `x ∈ A[2](ℂ)`.
3. `symQuadVal_eq_char_of_hasThetaCoords`: `symQuadVal L h_sym (u.expMap a) = χ (2 • a) ∈ {±1}`
   for ANY `HasThetaCoords` (including abstract Appell–Humbert data from `u.appell_humbert`).
4. Functoriality `symQuadVal_pull_additive` and `σ`-equivariance `symQuadVal_baseChange`.
5. `rm_fiberBundle_isSymmetric`: symmetry of `X.fiberBundle z` for any `RMConcreteFamily`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.NumberTheory.SemistableReduction
  New New.LineBundle New.ThetaTori New.Variety
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section SymNormFrame

variable {A : Over (Spec (.of ℂ))} [AddObj A] {ι : Type} (L : LineBundle A.left ι)

/-- The difference bundle `L ⊗ ([-1]^* L)⁻¹` for a line bundle `L` on `A`. -/
abbrev symDiffBundle : LineBundle A.left (ι × ι) :=
  L.mul (L.pull (-(𝟙 A)).left).inv

/-- A frame of `symDiffBundle L` normalized to `1` at `0` on every diagonal chart `(k, k)`. -/
def IsSymNormFrame (u : ι × ι → PointFn A.left) : Prop :=
  (symDiffBundle L).IsFrame u ∧
    ∀ k : ι, LandsIn (0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A).left (L.opens k) →
      u (k, k) (.of ℂ) (0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A).left = 1

lemma neg_id_zero_left :
    (0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A).left ≫ (-(𝟙 A)).left =
      (0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A).left := by
  rw [← Over.comp_left]; congr 1; simp [AddGrpObj.comp_neg]

lemma neg_id_of_two_smul_eq_zero {x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A} (hx : 2 • x = 0) :
    x.left ≫ (-(𝟙 A)).left = x.left := by
  rw [← Over.comp_left]; congr 1
  rw [AddGrpObj.comp_neg, Category.comp_id]
  exact (eq_neg_of_add_eq_zero_left (by rwa [two_smul] at hx)).symm

lemma landsIn_symDiffBundle_diag {x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A} (hx : 2 • x = 0) {k : ι}
    (hk : LandsIn x.left (L.opens k)) :
    LandsIn x.left ((symDiffBundle L).opens (k, k)) := by
  rw [LineBundle.mul_opens, landsIn_inf, LineBundle.inv_opens, LineBundle.pull_opens,
    landsIn_preimage, neg_id_of_two_smul_eq_zero hx]
  exact ⟨hk, hk⟩

/-- Existence of a normalized `[-1]`-frame for any symmetric line bundle `L`. -/
theorem exists_symNormFrame (h_sym : L.picClass = L.picClass.pull (-(𝟙 A)).left) :
    ∃ u : ι × ι → PointFn A.left, IsSymNormFrame L u := by
  let zero : Spec (.of ℂ) ⟶ A.left := (0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A).left
  have hzero_neg : zero ≫ (-(𝟙 A)).left = zero := neg_id_zero_left
  have hlands_z {k : ι} (hk : LandsIn zero (L.opens k)) :
      LandsIn zero ((symDiffBundle L).opens (k, k)) :=
    landsIn_symDiffBundle_diag L (by simp : (2 : ℕ) • (0 : 𝟙_ _ ⟶ A) = 0) hk
  obtain ⟨v, hv⟩ := picClass_eq_iff.mp h_sym
  obtain ⟨k₀, hk₀⟩ := L.exists_landsIn zero
  have hc_unit : IsUnit (v (k₀, k₀) (.of ℂ) zero) := hv.2 (k₀, k₀) (.of ℂ) zero (hlands_z hk₀)
  let c : ℂ := Ring.inverse (v (k₀, k₀) (.of ℂ) zero)
  let cFn : PointFn A.left := fun _ t ↦ (Spec.preimage (t ≫ A.hom)).hom c
  let u : ι × ι → PointFn A.left := fun idx B t ↦ cFn B t * v idx B t
  have hconst_reg : cFn.IsRegularOn ⊤ := by
    intro B B' ψ t _
    have hpre : Spec.preimage ((Spec.map ψ ≫ t) ≫ A.hom) = Spec.preimage (t ≫ A.hom) ≫ ψ :=
      Spec.map_inj.mp (by rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, Category.assoc])
    change (Spec.preimage ((Spec.map ψ ≫ t) ≫ A.hom)).hom c = _
    rw [hpre]; rfl
  have hc_unit' : IsUnit c := isUnit_iff_exists_inv.mpr ⟨_, Ring.inverse_mul_cancel _ hc_unit⟩
  have hu_frame : (symDiffBundle L).IsFrame u := by
    refine ⟨⟨fun idx ↦ (hconst_reg.mul (hv.1.1 idx)).mono (by simp),
      fun idx idx' B t ht ht' ↦ ?_⟩, fun idx B t ht ↦ ?_⟩
    · dsimp only [u]; rw [hv.1.2 idx idx' B t ht ht']; ring
    · exact (hc_unit'.map (Spec.preimage (t ≫ A.hom)).hom).mul (hv.2 idx B t ht)
  have hpre_zero : cFn (.of ℂ) zero = c := by
    have h1 : zero ≫ A.hom = 𝟙 (Spec (.of ℂ)) := Over.w (0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A)
    have h2 : Spec.preimage (zero ≫ A.hom) = 𝟙 (CommRingCat.of ℂ) :=
      Spec.map_inj.mp (by rw [Spec.map_preimage, h1, Spec.map_id])
    change (Spec.preimage (zero ≫ A.hom)).hom c = c
    rw [h2]; rfl
  have hu_k₀ : u (k₀, k₀) (.of ℂ) zero = 1 := by
    dsimp only [u]; rw [hpre_zero]; exact Ring.inverse_mul_cancel _ hc_unit
  have hu_norm : ∀ k : ι, LandsIn zero (L.opens k) → u (k, k) (.of ℂ) zero = 1 := fun k hk ↦ by
    have htr := hu_frame.1.2 (k, k) (k₀, k₀) (.of ℂ) zero (hlands_z hk) (hlands_z hk₀)
    have hg : (symDiffBundle L).transition (k, k) (k₀, k₀) (.of ℂ) zero = 1 := by
      change L.transition k k₀ (.of ℂ) zero * L.transition k₀ k (.of ℂ) (zero ≫ (-(𝟙 A)).left) = 1
      rw [hzero_neg]; exact L.transition_mul_transition hk hk₀
    rw [hg, one_mul, hu_k₀] at htr; exact htr
  exact ⟨u, hu_frame, hu_norm⟩

/-- Any two normalized `[-1]`-frames agree on every point landing in the chart open. -/
theorem symNormFrame_eq_on_opens (hconst : HasConstFunctions A.hom)
    {u w : ι × ι → PointFn A.left} (hu : IsSymNormFrame L u) (hw : IsSymNormFrame L w)
    (idx : ι × ι) (B : CommRingCat) (t : Spec B ⟶ A.left)
    (ht : LandsIn t ((symDiffBundle L).opens idx)) :
    u idx B t = w idx B t := by
  let zero : Spec (.of ℂ) ⟶ A.left := (0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A).left
  obtain ⟨k₀, hk₀⟩ := L.exists_landsIn zero
  have hlands_z : LandsIn zero ((symDiffBundle L).opens (k₀, k₀)) :=
    landsIn_symDiffBundle_diag L (by simp : (2 : ℕ) • (0 : 𝟙_ _ ⟶ A) = 0) hk₀
  obtain ⟨f, hf⟩ := hu.1.exists_eq_mul hw.1.1
  have hf_val : PointFn.ofSection f B t =
      (Spec.preimage (t ≫ A.hom)).hom (PointFn.ofSection f (.of ℂ) zero) := by
    have hpre_t : Spec.map (Spec.preimage (t ≫ A.hom)) ≫ zero ≫ A.hom = t ≫ A.hom := by
      rw [show zero ≫ A.hom = 𝟙 (Spec (.of ℂ)) from Over.w (0 : 𝟙_ _ ⟶ A), Category.comp_id,
        Spec.map_preimage]
    have h2 := hconst f B (Spec.map (Spec.preimage (t ≫ A.hom)) ≫ zero) t
      (by rw [Category.assoc]; exact hpre_t)
    rw [← h2]
    exact (PointFn.isRegularOn_ofSection f) (Spec.preimage (t ≫ A.hom)) zero landsIn_top
  have hf_zero : PointFn.ofSection f (.of ℂ) zero = 1 := by
    have h1 : w (k₀, k₀) (.of ℂ) zero = PointFn.ofSection f (.of ℂ) zero * u (k₀, k₀) (.of ℂ) zero :=
      hf (k₀, k₀) (.of ℂ) zero hlands_z
    rw [hw.2 k₀ hk₀, hu.2 k₀ hk₀, mul_one] at h1; exact h1.symm
  have hidx : w idx B t = PointFn.ofSection f B t * u idx B t := hf idx B t ht
  rw [hidx, hf_val, hf_zero, map_one, one_mul]

/-- The Mumford 2-torsion quadratic value `symQuadVal L h_sym x ∈ ℂ` at a 2-torsion point `x`. -/
def symQuadVal (h_sym : L.picClass = L.picClass.pull (-(𝟙 A)).left)
    (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A) : ℂ :=
  let u := (exists_symNormFrame L h_sym).choose
  let k := (L.exists_landsIn x.left).choose
  u (k, k) (.of ℂ) x.left

/-- `symQuadVal` is independent of the choice of normalized frame and diagonal chart. -/
theorem symQuadVal_eq (hconst : HasConstFunctions A.hom)
    (h_sym : L.picClass = L.picClass.pull (-(𝟙 A)).left)
    {x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A} (hx : 2 • x = 0)
    {w : ι × ι → PointFn A.left} (hw : IsSymNormFrame L w)
    {k : ι} (hk : LandsIn x.left (L.opens k)) :
    symQuadVal L h_sym x = w (k, k) (.of ℂ) x.left := by
  let u := (exists_symNormFrame L h_sym).choose
  have hu : IsSymNormFrame L u := (exists_symNormFrame L h_sym).choose_spec
  let k₀ := (L.exists_landsIn x.left).choose
  have hk₀ : LandsIn x.left (L.opens k₀) := (L.exists_landsIn x.left).choose_spec
  have hl₀ := landsIn_symDiffBundle_diag L hx hk₀
  have hl := landsIn_symDiffBundle_diag L hx hk
  change u (k₀, k₀) (.of ℂ) x.left = w (k, k) (.of ℂ) x.left
  rw [symNormFrame_eq_on_opens L hconst hu hw (k₀, k₀) (.of ℂ) x.left hl₀]
  have htr := hw.1.1.2 (k₀, k₀) (k, k) (.of ℂ) x.left hl₀ hl
  have hg : (symDiffBundle L).transition (k₀, k₀) (k, k) (.of ℂ) x.left = 1 := by
    change L.transition k₀ k (.of ℂ) x.left * L.transition k k₀ (.of ℂ) (x.left ≫ (-(𝟙 A)).left) = 1
    rw [neg_id_of_two_smul_eq_zero hx]; exact L.transition_mul_transition hk₀ hk
  rw [hg, one_mul] at htr; exact htr

end SymNormFrame

section AnalyticFormula

/-- For ANY uniformized symmetric line bundle `L` with Appell–Humbert theta coordinates
`(B, χ, θ)`, `symQuadVal L h_sym (u.expMap a) = χ (2 • a)` and `χ (2 • a) ∈ {1, -1}`. -/
theorem symQuadVal_eq_char_of_hasThetaCoords
    {A : Over (Spec (.of ℂ))} [AddObj A] {V : Type} [FinComplexSpace V]
    (u : Uniformisation A V) (hconst : HasConstFunctions A.hom) {ι : Type} (L : LineBundle A.left ι)
    {B : ThetaTori.LatticeForm u.lattice} {χ : V → ℂ} {θ : V → ι → ℂ}
    (hθ : HasThetaCoords u.lattice (atGeneric u.expMap) L B χ θ)
    (h_sym : L.picClass = L.picClass.pull (-(𝟙 A)).left)
    (a : V) (ha : 2 • u.expMap a = 0) :
    symQuadVal L h_sym (u.expMap a) = χ (2 • a) ∧ (χ (2 • a) = 1 ∨ χ (2 • a) = -1) := by
  obtain ⟨w, hw⟩ := exists_symNormFrame L h_sym
  let F : V →L[ℂ] V := -ContinuousLinearMap.id ℂ V
  have hF_e (z : V) : atGeneric u.expMap (F z) = atGeneric u.expMap z ≫ (-(𝟙 A)).left := by
    change (u.expMap (-z)).left = (u.expMap z).left ≫ (-(𝟙 A)).left
    rw [← Over.comp_left]; congr 1; rw [map_neg, AddGrpObj.comp_neg, Category.comp_id]
  have hF_lat : ∀ l ∈ u.lattice, F l ∈ u.lattice := fun l hl ↦ by simpa [F] using neg_mem hl
  have hθ_neg := hθ.pull F hF_e hF_lat
  obtain ⟨-, hχ_neg, c, hc⟩ := hθ.riemannForm_eq_of_isFrame hθ_neg hw.1
    (fun z ↦ u.holomorphicAt z) (fun l hl z ↦ u.atGeneric_add_of_mem l hl z)
  have hB_pull (z : V) : (B.pullForm F) z z = B z z := by change B (-z) (-z) = B z z; simp
  have hzero_eq : (0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A).left = atGeneric u.expMap 0 := by
    simp [atGeneric]
  have hc_one : c = 1 := by
    obtain ⟨k₀, hk₀⟩ := L.exists_landsIn (0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A).left
    have hθ0 : θ 0 k₀ ≠ 0 := isUnit_iff_ne_zero.mp ((hθ.hasFieldCoords 0 k₀).1.mp (hzero_eq ▸ hk₀))
    have h0 := hc k₀ k₀ 0 hθ0 (by simpa [F] using hθ0)
    rw [hB_pull, sub_self, zero_div, Complex.exp_zero, mul_one, ← hzero_eq, hw.2 k₀ hk₀] at h0
    have hθ0' : (θ ∘ F) 0 k₀ = θ 0 k₀ := by simp [F]
    rw [hθ0', mul_div_cancel_right₀ c hθ0] at h0; exact h0.symm
  have hχ_ne {l : V} (hl : l ∈ u.lattice) : χ l ≠ 0 := fun h0 ↦ by
    have hn := hθ.isAppellHumbert.norm_eq_one l hl; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hχ0 : χ 0 = 1 := by
    have hsc := hθ.isAppellHumbert.semicharacter 0 (zero_mem _) 0 (zero_mem _)
    simp only [add_zero, riemannForm_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one] at hsc
    exact mul_left_cancel₀ (hχ_ne (zero_mem _)) (by rw [mul_one]; exact hsc.symm)
  let l : V := 2 • a
  have hl : l ∈ u.lattice := (u.eq_zero_iff l).mpr (by rw [map_nsmul]; exact ha)
  have hχ_sq : χ l ^ 2 = 1 := by
    have hsc := hθ.isAppellHumbert.semicharacter l hl (-l) (neg_mem hl)
    have hrf : B.riemannForm (-l) l = 0 := by rw [map_neg, LinearMap.neg_apply, riemannForm_self, neg_zero]
    rw [add_neg_cancel, hχ0, hrf, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hsc
    have hneg : χ (-l) = χ l := by simpa [F] using (hχ_neg l hl).symm
    rw [hneg, ← sq] at hsc; exact hsc.symm
  have hθ_rel (k : ι) : θ a k = χ l * θ (-a) k := by
    have htr := (hθ.mem_thetaSpace k).2 l hl (-a)
    have hadd : -a + l = a := by dsimp only [l]; rw [two_nsmul, neg_add_cancel_left]
    have hexp : B l (-a) + B l l / 2 = 0 := by
      have h1 : B l (-a) = -(2 * B a a) := by
        dsimp only [l]; rw [two_nsmul, map_add, _root_.add_apply, map_neg]; ring
      have h2 : B l l = 4 * B a a := by
        dsimp only [l]; rw [two_nsmul, map_add, map_add, _root_.add_apply]; ring
      rw [h1, h2]; ring
    rw [hadd, hexp, Complex.exp_zero, mul_one] at htr; exact htr
  obtain ⟨k, hk⟩ := L.exists_landsIn (u.expMap a).left
  have hθa : θ a k ≠ 0 := isUnit_iff_ne_zero.mp ((hθ.hasFieldCoords a k).1.mp hk)
  have hθna : θ (-a) k ≠ 0 := fun h0 ↦ hθa (by rw [hθ_rel k, h0, mul_zero])
  have hval : symQuadVal L h_sym (u.expMap a) = χ l := by
    rw [symQuadVal_eq L hconst h_sym ha hw hk]
    change w (k, k) (.of ℂ) (atGeneric u.expMap a) = χ l
    rw [hc k k a hθa (by simpa [F] using hθna), hc_one, hB_pull, sub_self, zero_div,
      Complex.exp_zero, one_mul, one_mul]
    change θ (-a) k / θ a k = χ l
    rw [hθ_rel k, div_eq_iff (mul_ne_zero (hχ_ne hl) hθna)]
    rw [show χ l * (χ l * θ (-a) k) = χ l ^ 2 * θ (-a) k by ring, hχ_sq, one_mul]
  exact ⟨hval, sq_eq_one_iff.mp hχ_sq⟩

end AnalyticFormula

section Functoriality

private lemma pull_symDiffFrame {A₁ A₂ : Over (Spec (.of ℂ))} [AddObj A₁] [AddObj A₂]
    {g : A₁.left ⟶ A₂.left} (hneg : (-(𝟙 A₁)).left ≫ g = g ≫ (-(𝟙 A₂)).left)
    {ι : Type} {L₂ : LineBundle A₂.left ι} {w₂ : ι × ι → PointFn A₂.left}
    (hw₂ : (symDiffBundle L₂).IsFrame w₂) :
    (symDiffBundle (L₂.pull g)).IsFrame (fun idx B t ↦ w₂ idx B (t ≫ g)) := by
  have hlands (idx : ι × ι) {B : CommRingCat} (t : Spec B ⟶ A₁.left) :
      LandsIn t ((symDiffBundle (L₂.pull g)).opens idx) ↔
        LandsIn (t ≫ g) ((symDiffBundle L₂).opens idx) := by
    simp only [LineBundle.mul_opens, landsIn_inf, LineBundle.inv_opens, LineBundle.pull_opens,
      landsIn_preimage, Category.assoc, hneg]
  refine ⟨⟨fun idx B B' ψ t ht ↦ ?_, fun idx idx' B t ht ht' ↦ ?_⟩, fun idx B t ht ↦ ?_⟩
  · change w₂ idx B' ((Spec.map ψ ≫ t) ≫ g) = _
    rw [Category.assoc]; exact hw₂.1.1 idx ψ (t ≫ g) ((hlands idx t).mp ht)
  · have htr := hw₂.1.2 idx idx' B (t ≫ g) ((hlands idx t).mp ht) ((hlands idx' t).mp ht')
    change w₂ idx B (t ≫ g) = L₂.transition idx.1 idx'.1 B (t ≫ g) *
      L₂.transition idx'.2 idx.2 B ((t ≫ g) ≫ (-(𝟙 A₂)).left) * w₂ idx' B (t ≫ g) at htr
    change w₂ idx B (t ≫ g) = L₂.transition idx.1 idx'.1 B (t ≫ g) *
      L₂.transition idx'.2 idx.2 B ((t ≫ (-(𝟙 A₁)).left) ≫ g) * w₂ idx' B (t ≫ g)
    rw [Category.assoc, hneg, ← Category.assoc]; exact htr
  · exact hw₂.2 idx B (t ≫ g) ((hlands idx t).mp ht)

private lemma isAdditive_neg_comp {A₁ A₂ : Over (Spec (.of ℂ))} [AddObj A₁] [AddObj A₂]
    (f : A₁ ⟶ A₂) [IsAdditive f] : (-(𝟙 A₁)).left ≫ f.left = f.left ≫ (-(𝟙 A₂)).left := by
  rw [← Over.comp_left, ← Over.comp_left]; congr 1
  rw [AddGrpObj.comp_neg, AddGrpObj.neg_comp, Category.id_comp, Category.comp_id]

private lemma isGroupBaseChange_neg_comp {S S' : Scheme} {b : S' ⟶ S} {O : Type} [CommRing O]
    {A : Over S} {A' : Over S'} [AddObj A] [AddObj A'] [ModuleObj O A] [ModuleObj O A']
    {p : (Over.map b).obj A' ⟶ A} (hbc : IsGroupBaseChange (R := O) b p) :
    (-(𝟙 A')).left ≫ p.left = p.left ≫ (-(𝟙 A)).left := by
  have h1 : hbc.pointEquiv (-(𝟙 A')) = -(hbc.pointEquiv (𝟙 A')) := map_neg _ _
  have h2 : -(hbc.pointEquiv (𝟙 A')) = hbc.pointEquiv (𝟙 A') ≫ (-(𝟙 A)) := by
    rw [AddGrpObj.comp_neg, Category.comp_id]
  simpa [IsGroupBaseChange.pointEquiv_apply] using congrArg Over.Hom.left (h1.trans h2)

/-- Pullback of a symmetric bundle along an additive morphism is symmetric. -/
lemma picClass_pull_isSymmetric_of_isAdditive {A₁ A₂ : Over (Spec (.of ℂ))} [AddObj A₁] [AddObj A₂]
    (f : A₁ ⟶ A₂) [IsAdditive f] {ι : Type} (L₂ : LineBundle A₂.left ι)
    (h_sym₂ : L₂.picClass = L₂.picClass.pull (-(𝟙 A₂)).left) :
    (L₂.pull f.left).picClass = (L₂.pull f.left).picClass.pull (-(𝟙 A₁)).left := by
  rw [← Pic.pull_picClass, ← Pic.pull_comp, isAdditive_neg_comp f, Pic.pull_comp]
  exact congrArg (Pic.pull f.left) h_sym₂

/-- Functoriality of `symQuadVal` under additive morphisms `f : A₁ ⟶ A₂`. -/
theorem symQuadVal_pull_additive {A₁ A₂ : Over (Spec (.of ℂ))} [AddObj A₁] [AddObj A₂]
    (f : A₁ ⟶ A₂) [IsAdditive f] (hconst₁ : HasConstFunctions A₁.hom)
    (hconst₂ : HasConstFunctions A₂.hom) {ι : Type} (L₂ : LineBundle A₂.left ι)
    (h_sym₂ : L₂.picClass = L₂.picClass.pull (-(𝟙 A₂)).left)
    {x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A₁} (hx : 2 • x = 0) :
    symQuadVal (L₂.pull f.left) (picClass_pull_isSymmetric_of_isAdditive f L₂ h_sym₂) x =
      symQuadVal L₂ h_sym₂ (x ≫ f) := by
  obtain ⟨w₂, hw₂⟩ := exists_symNormFrame L₂ h_sym₂
  have hzero_f : (0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A₁).left ≫ f.left =
      (0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A₂).left := by
    rw [← Over.comp_left]; congr 1; exact AddMonObj.zero_comp f
  have hw₁ : IsSymNormFrame (L₂.pull f.left) (fun idx B t ↦ w₂ idx B (t ≫ f.left)) :=
    ⟨pull_symDiffFrame (isAdditive_neg_comp f) hw₂.1, fun k hk ↦ by
      change w₂ (k, k) (.of ℂ) ((0 : 𝟙_ _ ⟶ A₁).left ≫ f.left) = 1
      rw [hzero_f]; exact hw₂.2 k (by rwa [← hzero_f, ← landsIn_preimage])⟩
  have hfx : 2 • (x ≫ f) = 0 := by rw [← AddMonObj.nsmul_comp, hx, AddMonObj.zero_comp]
  obtain ⟨k, hk⟩ := L₂.exists_landsIn (x ≫ f).left
  have hk₁ : LandsIn x.left ((L₂.pull f.left).opens k) := by
    rw [LineBundle.pull_opens, landsIn_preimage]; exact hk
  rw [symQuadVal_eq (L₂.pull f.left) hconst₁ _ hx hw₁ hk₁, symQuadVal_eq L₂ hconst₂ h_sym₂ hfx hw₂ hk]
  rfl

/-- Pullback of a symmetric bundle along an `IsGroupBaseChange` morphism is symmetric. -/
lemma picClass_pull_isSymmetric_of_isGroupBaseChange {O : Type} [CommRing O]
    {A₁ A₂ : Over (Spec (.of ℂ))} [AddObj A₁] [AddObj A₂] [ModuleObj O A₁] [ModuleObj O A₂]
    {σ : ℂ ≃+* ℂ} {p : (Over.map (specMap σ.toRingHom)).obj A₁ ⟶ A₂}
    (hbc : IsGroupBaseChange (R := O) (specMap σ.toRingHom) p)
    {ι : Type} (L₂ : LineBundle A₂.left ι)
    (h_sym₂ : L₂.picClass = L₂.picClass.pull (-(𝟙 A₂)).left) :
    (L₂.pull (Y := A₁.left) p.left).picClass =
      (L₂.pull (Y := A₁.left) p.left).picClass.pull (-(𝟙 A₁)).left := by
  rw [← Pic.pull_picClass, ← Pic.pull_comp, isGroupBaseChange_neg_comp hbc, Pic.pull_comp]
  exact congrArg (Pic.pull p.left) h_sym₂

/-- `σ`-equivariance of `symQuadVal` along `IsGroupBaseChange (specMap σ)`. -/
theorem symQuadVal_baseChange {O : Type} [CommRing O]
    {A₁ A₂ : Over (Spec (.of ℂ))} [AddObj A₁] [AddObj A₂] [ModuleObj O A₁] [ModuleObj O A₂]
    {σ : ℂ ≃+* ℂ} {p : (Over.map (specMap σ.toRingHom)).obj A₁ ⟶ A₂}
    (hbc : IsGroupBaseChange (R := O) (specMap σ.toRingHom) p)
    (hconst₁ : HasConstFunctions A₁.hom) (hconst₂ : HasConstFunctions A₂.hom)
    {ι : Type} (L₂ : LineBundle A₂.left ι)
    (h_sym₂ : L₂.picClass = L₂.picClass.pull (-(𝟙 A₂)).left)
    {x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A₂} (hx : 2 • x = 0) :
    symQuadVal (L₂.pull (Y := A₁.left) p.left)
        (picClass_pull_isSymmetric_of_isGroupBaseChange hbc L₂ h_sym₂) (hbc.pullSection x) =
      σ (symQuadVal L₂ h_sym₂ x) := by
  obtain ⟨w₂, hw₂⟩ := exists_symNormFrame L₂ h_sym₂
  have hzero_p : (0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A₁).left ≫ p.left =
      specMap σ.toRingHom ≫ (0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A₂).left := by
    have h0 : hbc.pullSection (0 : 𝟙_ _ ⟶ A₂) = 0 := map_zero _
    simpa only [h0] using hbc.pullSection_comp (0 : 𝟙_ _ ⟶ A₂)
  have hw₁ : IsSymNormFrame (L₂.pull (Y := A₁.left) p.left)
      (fun idx B t ↦ w₂ idx B (t ≫ p.left)) :=
    ⟨pull_symDiffFrame (isGroupBaseChange_neg_comp hbc) hw₂.1, fun k hk ↦ by
      change w₂ (k, k) (.of ℂ) ((0 : 𝟙_ _ ⟶ A₁).left ≫ p.left) = 1
      rw [hzero_p]
      have hk0 : LandsIn (0 : 𝟙_ (Over (Spec (.of ℂ))) ⟶ A₂).left (L₂.opens k) := by
        rw [LineBundle.pull_opens, landsIn_preimage, hzero_p] at hk
        have hcomp := hk.comp (specMap σ.symm.toRingHom)
        rwa [← Category.assoc, show specMap σ.symm.toRingHom ≫ specMap σ.toRingHom = 𝟙 _ by
          rw [specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          convert Spec.map_id (CommRingCat.of ℂ)
          apply CommRingCat.hom_ext; ext z; exact σ.symm_apply_apply z, Category.id_comp] at hcomp
      have hl0 := landsIn_symDiffBundle_diag L₂ (by simp : (2 : ℕ) • (0 : 𝟙_ _ ⟶ A₂) = 0) hk0
      rw [hw₂.1.1.1 (k, k) (CommRingCat.ofHom σ.toRingHom) _ hl0, hw₂.2 k hk0, map_one]⟩
  have hx₁ : 2 • hbc.pullSection x = 0 := by rw [← map_nsmul, hx, map_zero]
  obtain ⟨k, hk⟩ := L₂.exists_landsIn x.left
  have hk₁ : LandsIn (hbc.pullSection x).left ((L₂.pull (Y := A₁.left) p.left).opens k) := by
    rw [LineBundle.pull_opens, landsIn_preimage, hbc.pullSection_comp x]; exact hk.comp _
  rw [symQuadVal_eq (L₂.pull (Y := A₁.left) p.left) hconst₁ _ hx₁ hw₁ hk₁,
    symQuadVal_eq L₂ hconst₂ h_sym₂ hx hw₂ hk]
  change w₂ (k, k) (.of ℂ) ((hbc.pullSection x).left ≫ p.left) = _
  rw [hbc.pullSection_comp x]
  exact hw₂.1.1.1 (k, k) (CommRingCat.ofHom σ.toRingHom) x.left (landsIn_symDiffBundle_diag L₂ hx hk)

end Functoriality

section RMFiberSym

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Every complex fiber bundle `X.fiberBundle z` of an `RMConcreteFamily` is symmetric. -/
theorem rm_fiberBundle_isSymmetric
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (z : Spec (.of ℂ) ⟶ X.U_ab.toScheme) :
    (X.fiberBundle z).picClass = (X.fiberBundle z).picClass.pull (-(𝟙 (X.fiber z))).left := by
  let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) z
  have hneg := (rm_picClass_neg_and_pairing_diag P he hn hr hr1 i ιO X
    (hbc.pointEquiv (𝟙 (X.fiber z)))).1
  calc (X.fiberBundle z).picClass
      = (X.fiberBundle z).picClass.atPoint (𝟙 (X.fiber z)) := by simp [Pic.atPoint]
    _ = X.N_U.picClass.atPoint (hbc.pointEquiv (𝟙 (X.fiber z))) := hbc.atPoint_picClass_pull _
    _ = X.N_U.picClass.atPoint (-hbc.pointEquiv (𝟙 (X.fiber z))) := hneg.symm
    _ = (X.fiberBundle z).picClass.atPoint (-(𝟙 (X.fiber z))) := by
        rw [← map_neg, ← hbc.atPoint_picClass_pull]
    _ = (X.fiberBundle z).picClass.pull (-(𝟙 (X.fiber z))).left := rfl

end RMFiberSym

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
