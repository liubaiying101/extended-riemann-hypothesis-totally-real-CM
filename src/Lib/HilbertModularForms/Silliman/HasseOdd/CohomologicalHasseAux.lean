module

public import TauCeti.AlgebraicGeometry.Frobenius.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Frobenius Line-Bundle and Dual-Cancellation Helpers (`CohomologicalHasseAux`)

Provides:
1. `glueModuleHomOfOpenCover`: glues compatible local `Γ(X, V)`-linear maps over an open cover
   into a global morphism `M ⟶ N` in `X.Modules`.
2. `frobeniusPullbackIsoTensorPow`: canonical isomorphism
   `((InvertibleSheaf.pullback (S.frobenius p hS)).obj L).obj ≅ (TauCeti.tensorPow L p).obj`
   for any `InvertibleSheaf S` over an `𝔽_p`-scheme `S`.
3. `tensorPowDualEvalIso` and `tensorPowCancelOneDualIso`: canonical dual cancellation isomorphisms
   for `TauCeti.tensorPow L n`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory
  MonoidalCategory Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Silliman.HasseOdd

section GluingModuleHom

lemma glueModuleHom_existsUnique {X : Scheme.{0}} {M N : X.Modules}
    {ι : Type*} (U : ι → X.Opens) (hcov : ⨆ i, U i = ⊤)
    (φ : ∀ i (V : X.Opens), V ≤ U i → (Γ(M, V) →ₗ[Γ(X, V)] Γ(N, V)))
    (hnat : ∀ i {V₁ V₂ : X.Opens} (h₁ : V₁ ≤ U i) (h₂ : V₂ ≤ U i) (j : V₁ ⟶ V₂)
      (s : Γ(M, V₂)),
      φ i V₁ h₁ (M.presheaf.map j.op s) = N.presheaf.map j.op (φ i V₂ h₂ s))
    (hcompat : ∀ i j (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j) (s : Γ(M, V)),
      φ i V hi s = φ j V hj s)
    (W : X.Opens) (s : Γ(M, W)) :
    ∃! t : Γ(N, W), ∀ i : ι,
      N.presheaf.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op t =
        φ i (W ⊓ U i) inf_le_right (M.presheaf.map (homOfLE inf_le_left).op s) := by
  let Nsh : TopCat.Sheaf Ab X := (SheafOfModules.toSheaf X.ringCatSheaf).obj N
  let V : ι → X.Opens := fun i ↦ W ⊓ U i
  have hVcov : ⨆ i, V i = W := by rw [← inf_iSup_eq, hcov, inf_top_eq]
  refine TopCat.Sheaf.existsUnique_gluing' Nsh V W (fun i ↦ homOfLE inf_le_left) hVcov.ge _
    fun i j ↦ ?_
  change N.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op _ =
    N.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op _
  rw [← hnat i (inf_le_left.trans inf_le_right) inf_le_right,
    ← hnat j (inf_le_right.trans inf_le_right) inf_le_right,
    ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp, ← op_comp,
    ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp, ← op_comp]
  exact hcompat i j (V i ⊓ V j) _ _ _

/-- Glue compatible local `Γ(X, V)`-linear maps over an open cover `{U i}` (`⨆ i, U i = ⊤`)
into a morphism `M ⟶ N` in `X.Modules`. -/
def glueModuleHomOfOpenCover {X : Scheme.{0}} {M N : X.Modules}
    {ι : Type*} (U : ι → X.Opens) (hcov : ⨆ i, U i = ⊤)
    (φ : ∀ i (V : X.Opens), V ≤ U i → (Γ(M, V) →ₗ[Γ(X, V)] Γ(N, V)))
    (hnat : ∀ i {V₁ V₂ : X.Opens} (h₁ : V₁ ≤ U i) (h₂ : V₂ ≤ U i) (j : V₁ ⟶ V₂)
      (s : Γ(M, V₂)),
      φ i V₁ h₁ (M.presheaf.map j.op s) = N.presheaf.map j.op (φ i V₂ h₂ s))
    (hcompat : ∀ i j (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j) (s : Γ(M, V)),
      φ i V hi s = φ j V hj s) :
    M ⟶ N where
  val :=
    { app := fun W ↦ ModuleCat.ofHom
        { toFun := fun s ↦ (glueModuleHom_existsUnique U hcov φ hnat hcompat W.unop s).choose
          map_add' := fun (s₁ s₂ : Γ(M, W.unop)) ↦ by
            refine ((glueModuleHom_existsUnique U hcov φ hnat hcompat W.unop (s₁ + s₂)).choose_spec.2
              ((glueModuleHom_existsUnique U hcov φ hnat hcompat W.unop s₁).choose +
                (glueModuleHom_existsUnique U hcov φ hnat hcompat W.unop s₂).choose)
              fun i ↦ ?_).symm
            rw [map_add,
              (glueModuleHom_existsUnique U hcov φ hnat hcompat W.unop s₁).choose_spec.1 i,
              (glueModuleHom_existsUnique U hcov φ hnat hcompat W.unop s₂).choose_spec.1 i,
              map_add, _root_.map_add]
          map_smul' := fun (r : Γ(X, W.unop)) (s : Γ(M, W.unop)) ↦ by
            refine ((glueModuleHom_existsUnique U hcov φ hnat hcompat W.unop (r • s)).choose_spec.2
              (r • (glueModuleHom_existsUnique U hcov φ hnat hcompat W.unop s).choose)
              fun i ↦ ?_).symm
            rw [Scheme.Modules.map_smul,
              (glueModuleHom_existsUnique U hcov φ hnat hcompat W.unop s).choose_spec.1 i,
              Scheme.Modules.map_smul, _root_.map_smul] }
      naturality := fun {W₂ W₁} j ↦ by
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun (s : Γ(M, W₂.unop)) ↦ ?_
        change (glueModuleHom_existsUnique U hcov φ hnat hcompat W₁.unop
            (M.presheaf.map j s)).choose =
          N.presheaf.map j ((glueModuleHom_existsUnique U hcov φ hnat hcompat W₂.unop s).choose)
        symm
        refine (glueModuleHom_existsUnique U hcov φ hnat hcompat W₁.unop
          (M.presheaf.map j s)).choose_spec.2
          (N.presheaf.map j ((glueModuleHom_existsUnique U hcov φ hnat hcompat W₂.unop s).choose))
          fun i ↦ ?_
        have hj : W₁.unop ⟶ W₂.unop := j.unop
        let k : W₁.unop ⊓ U i ⟶ W₂.unop ⊓ U i := homOfLE (inf_le_inf_right (U i) (leOfHom hj))
        have hcomp_op : j ≫ (homOfLE (inf_le_left : W₁.unop ⊓ U i ≤ W₁.unop)).op =
            (homOfLE (inf_le_left : W₂.unop ⊓ U i ≤ W₂.unop)).op ≫ k.op := rfl
        rw [← ConcreteCategory.comp_apply, ← N.presheaf.map_comp, hcomp_op, N.presheaf.map_comp,
          ConcreteCategory.comp_apply,
          (glueModuleHom_existsUnique U hcov φ hnat hcompat W₂.unop s).choose_spec.1 i,
          ← hnat i inf_le_right inf_le_right k,
          ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp, ← hcomp_op, M.presheaf.map_comp,
          ConcreteCategory.comp_apply] }

@[simp]
lemma glueModuleHomOfOpenCover_app {X : Scheme.{0}} {M N : X.Modules}
    {ι : Type*} (U : ι → X.Opens) (hcov : ⨆ i, U i = ⊤)
    (φ : ∀ i (V : X.Opens), V ≤ U i → (Γ(M, V) →ₗ[Γ(X, V)] Γ(N, V)))
    (hnat : ∀ i {V₁ V₂ : X.Opens} (h₁ : V₁ ≤ U i) (h₂ : V₂ ≤ U i) (j : V₁ ⟶ V₂)
      (s : Γ(M, V₂)),
      φ i V₁ h₁ (M.presheaf.map j.op s) = N.presheaf.map j.op (φ i V₂ h₂ s))
    (hcompat : ∀ i j (V : X.Opens) (hi : V ≤ U i) (hj : V ≤ U j) (s : Γ(M, V)),
      φ i V hi s = φ j V hj s)
    (i : ι) (V : X.Opens) (hV : V ≤ U i) (s : Γ(M, V)) :
    (glueModuleHomOfOpenCover U hcov φ hnat hcompat).app V s = φ i V hV s := by
  change (glueModuleHom_existsUnique U hcov φ hnat hcompat V s).choose = φ i V hV s
  symm
  refine (glueModuleHom_existsUnique U hcov φ hnat hcompat V s).choose_spec.2 (φ i V hV s) fun j ↦ ?_
  rw [← hnat i (inf_le_left.trans hV) hV (homOfLE inf_le_left)]
  exact hcompat i j (V ⊓ U j) (inf_le_left.trans hV) inf_le_right _

end GluingModuleHom

section FrobeniusPullbackLineBundle

/-- Canonical isomorphism identifying the Frobenius pullback of a line bundle `L` on an
`𝔽_p`-scheme `S` with its `p`-th tensor power `L^{⊗ p}` (`F_S^* s ↦ s^{⊗ p}`). -/
def frobeniusPullbackIsoTensorPow (p : ℕ) [hp : Fact p.Prime] {S : Scheme.{0}}
    (hS : (p : Γ(S, ⊤)) = 0) (L : InvertibleSheaf S) :
    ((InvertibleSheaf.pullback (S.frobenius p hS)).obj L).obj ≅
      (TauCeti.tensorPow L p).obj := by
  let F_S := S.frobenius p hS
  let U : S → S.Opens := fun x ↦ (exists_mem_trivialization L.obj x).choose
  let t := fun x : S ↦ (exists_mem_trivialization L.obj x).choose_spec.choose
  have hxU : ∀ x : S, x ∈ U x :=
    fun x ↦ (exists_mem_trivialization L.obj x).choose_spec.choose_spec
  have hcov : ⨆ x : S, U x = ⊤ :=
    top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩
  let N_pow : S.Modules := TauCeti.tensorPow L.obj p
  let N_pf : S.Modules := (Scheme.Modules.pushforward F_S).obj N_pow
  let resF (V : S.Opens) : F_S ⁻¹ᵁ V ⟶ V := homOfLE (Scheme.frobenius_preimage hS V).le
  have hF_app (V : S.Opens) (a : Γ(S, V)) :
      F_S.app V a = S.presheaf.map (resF V).op a ^ p := by
    rw [Scheme.Hom.app_eq_appLE]
    exact Scheme.frobenius_appLE_apply hS V (F_S ⁻¹ᵁ V) le_rfl a
  have hp_V (V : S.Opens) : (p : Γ(S, V)) = 0 := by
    have htop : (S.presheaf.map V.leTop.op).hom (p : Γ(S, ⊤)) = (p : Γ(S, V)) :=
      map_natCast _ p
    rw [← htop, hS, map_zero]
  let coord (x : S) {V : S.Opens} (hV : V ≤ U x) (s : Γ(L.obj, V)) : Γ(S, V) :=
    (existsUnique_eq_smul_map_trivializationGenerator L.obj (t x) (homOfLE hV) s).exists.choose
  have hcoord (x : S) {V : S.Opens} (hV : V ≤ U x) (s : Γ(L.obj, V)) :
      coord x hV s • L.obj.presheaf.map (homOfLE hV).op (trivializationGenerator L.obj (t x)) = s :=
    (existsUnique_eq_smul_map_trivializationGenerator L.obj (t x) (homOfLE hV) s).exists.choose_spec.symm
  have hcoord_uniq (x : S) {V : S.Opens} (hV : V ≤ U x) (s : Γ(L.obj, V)) (r : Γ(S, V))
      (hr : r • L.obj.presheaf.map (homOfLE hV).op (trivializationGenerator L.obj (t x)) = s) :
      r = coord x hV s :=
    (existsUnique_eq_smul_map_trivializationGenerator L.obj (t x) (homOfLE hV) s).unique hr.symm
      (hcoord x hV s).symm
  let φ_fun (x : S) (V : S.Opens) (hV : V ≤ U x) (s : Γ(L.obj, V)) : Γ(N_pf, V) :=
    N_pow.presheaf.map (resF V).op
      ((coord x hV s) ^ p •
        Scheme.Modules.tensorPowSection
          (L.obj.presheaf.map (homOfLE hV).op (trivializationGenerator L.obj (t x))) p)
  let φ_loc (x : S) (V : S.Opens) (hV : V ≤ U x) :
      Γ(L.obj, V) →ₗ[Γ(S, V)] Γ(N_pf, V) :=
    { toFun := φ_fun x V hV
      map_add' := fun s₁ s₂ ↦ by
        have ha : coord x hV (s₁ + s₂) = coord x hV s₁ + coord x hV s₂ := by
          symm
          refine hcoord_uniq x hV (s₁ + s₂) (coord x hV s₁ + coord x hV s₂) ?_
          rw [add_smul, hcoord, hcoord]
        have hadd_p (a b : Γ(S, V)) : (a + b) ^ p = a ^ p + b ^ p := by
          rw [add_pow, Finset.sum_range_succ, Finset.sum_eq_single 0]
          · simp [add_comm]
          · intro k hk hk0
            obtain ⟨m, hm⟩ := Nat.Prime.dvd_choose_self hp.out hk0 (Finset.mem_range.mp hk)
            rw [hm, Nat.cast_mul, hp_V V, zero_mul, mul_zero]
          · intro h0
            exact absurd (Finset.mem_range.mpr (Nat.Prime.pos hp.out)) h0
        dsimp only [φ_fun]
        rw [ha, hadd_p, add_smul, map_add]
        rfl
      map_smul' := fun r s ↦ by
        change φ_fun x V hV (r • s) = r • φ_fun x V hV s
        have hm : coord x hV (r • s) = r * coord x hV s := by
          symm
          refine hcoord_uniq x hV (r • s) (r * coord x hV s) ?_
          rw [mul_smul, hcoord]
        dsimp only [φ_fun]
        rw [hm, mul_pow, ← smul_smul, Scheme.Modules.map_smul, map_pow]
        change (S.presheaf.map (resF V).op r) ^ p • N_pow.presheaf.map (resF V).op _ =
          F_S.app V r • N_pow.presheaf.map (resF V).op _
        rw [hF_app] }
  have hnat : ∀ (x : S) {V₁ V₂ : S.Opens} (h₁ : V₁ ≤ U x) (h₂ : V₂ ≤ U x) (j : V₁ ⟶ V₂)
      (s : Γ(L.obj, V₂)),
      φ_loc x V₁ h₁ (L.obj.presheaf.map j.op s) = N_pf.presheaf.map j.op (φ_loc x V₂ h₂ s) := by
    intro x V₁ V₂ h₁ h₂ j s
    change φ_fun x V₁ h₁ (L.obj.presheaf.map j.op s) = N_pf.presheaf.map j.op (φ_fun x V₂ h₂ s)
    dsimp only [φ_fun]
    have hc : coord x h₁ (L.obj.presheaf.map j.op s) = S.presheaf.map j.op (coord x h₂ s) := by
      symm
      refine hcoord_uniq x h₁ _ _ ?_
      rw [show homOfLE h₁ = j ≫ homOfLE h₂ from rfl, op_comp, L.obj.presheaf.map_comp,
        ConcreteCategory.comp_apply, ← Scheme.Modules.map_smul, hcoord]
    rw [hc, ← map_pow]
    change N_pow.presheaf.map (resF V₁).op _ =
      N_pow.presheaf.map ((Opens.map F_S.base).map j).op (N_pow.presheaf.map (resF V₂).op _)
    have hcomm : (Opens.map F_S.base).map j ≫ resF V₂ = resF V₁ ≫ j := rfl
    rw [← ConcreteCategory.comp_apply, ← N_pow.presheaf.map_comp, ← op_comp, hcomm,
      op_comp, N_pow.presheaf.map_comp, ConcreteCategory.comp_apply,
      Scheme.Modules.map_smul, Scheme.Modules.map_tensorPowSection,
      Scheme.Modules.map_smul, Scheme.Modules.map_tensorPowSection]
    symm
    rw [Scheme.Modules.map_smul, Scheme.Modules.map_tensorPowSection]
    congr 3
    rw [← ConcreteCategory.comp_apply, ← L.obj.presheaf.map_comp, ← op_comp]
    rfl
  have hcompat : ∀ (x y : S) (V : S.Opens) (hx : V ≤ U x) (hy : V ≤ U y) (s : Γ(L.obj, V)),
      φ_loc x V hx s = φ_loc y V hy s := by
    intro x y V hx hy s
    change φ_fun x V hx s = φ_fun y V hy s
    dsimp only [φ_fun]
    let g_x := L.obj.presheaf.map (homOfLE hx).op (trivializationGenerator L.obj (t x))
    let g_y := L.obj.presheaf.map (homOfLE hy).op (trivializationGenerator L.obj (t y))
    let u := coord x hx g_y
    have hu : u • g_x = g_y := hcoord x hx g_y
    have hcr : coord x hx s = coord y hy s * u := by
      symm
      refine hcoord_uniq x hx s (coord y hy s * u) ?_
      rw [mul_smul, hu, hcoord]
    change N_pow.presheaf.map (resF V).op ((coord x hx s) ^ p • Scheme.Modules.tensorPowSection g_x p) =
      N_pow.presheaf.map (resF V).op ((coord y hy s) ^ p • Scheme.Modules.tensorPowSection g_y p)
    rw [hcr, mul_pow, ← smul_smul, ← Scheme.Modules.tensorPowSection_smul, hu]
  let ψ : L.obj ⟶ N_pf := glueModuleHomOfOpenCover U hcov φ_loc hnat hcompat
  let α : (Scheme.Modules.pullback F_S).obj L.obj ⟶ N_pow :=
    ((Scheme.Modules.pullbackPushforwardAdjunction F_S).homEquiv L.obj N_pow).symm ψ
  have hα_iso : IsIso α := by
    refine Scheme.Modules.isIso_of_forall_exists_bijective_smul α fun x ↦ ?_
    let gen_x := trivializationGenerator L.obj (t x)
    refine ⟨F_S ⁻¹ᵁ U x, (Scheme.frobenius_preimage hS (U x)).symm ▸ hxU x,
      F_S.pullbackSections L.obj (U x) gen_x, fun W i ↦ ?_⟩
    have hα_app : α.app (F_S ⁻¹ᵁ U x) (F_S.pullbackSections L.obj (U x) gen_x) =
        N_pow.presheaf.map (resF (U x)).op (Scheme.Modules.tensorPowSection gen_x p) := by
      have hadj := (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply F_S α (U x)
        gen_x).symm
      rw [show ((Scheme.Modules.pullbackPushforwardAdjunction F_S).homEquiv L.obj N_pow) α = ψ from
        Equiv.apply_symm_apply _ ψ] at hadj
      change _ = ψ.app (U x) gen_x at hadj
      rw [hadj]
      change (glueModuleHomOfOpenCover U hcov φ_loc hnat hcompat).app (U x) gen_x = _
      rw [glueModuleHomOfOpenCover_app U hcov φ_loc hnat hcompat x (U x) le_rfl gen_x]
      change φ_fun x (U x) le_rfl gen_x = _
      dsimp only [φ_fun]
      have hc1 : coord x le_rfl gen_x = 1 := by
        symm
        refine hcoord_uniq x le_rfl gen_x 1 ?_
        rw [one_smul, show (homOfLE (le_rfl : U x ≤ U x)).op = 𝟙 _ from rfl, L.obj.presheaf.map_id]
        rfl
      rw [hc1, one_pow, one_smul, show (homOfLE (le_rfl : U x ≤ U x)).op = 𝟙 _ from rfl,
        L.obj.presheaf.map_id]
      rfl
    have hbij_gen : ∀ (W'' : S.Opens) (j'' : W'' ⟶ U x),
        Function.Bijective fun r : Γ(S, W'') ↦ r • L.obj.presheaf.map j''.op gen_x := by
      intro W'' j''
      refine ⟨fun r₁ r₂ hr ↦ ?_, fun s ↦ ?_⟩
      · exact (existsUnique_eq_smul_map_trivializationGenerator L.obj (t x) j''
          (r₁ • L.obj.presheaf.map j''.op gen_x)).unique rfl hr
      · obtain ⟨r, hr, -⟩ := existsUnique_eq_smul_map_trivializationGenerator L.obj (t x) j'' s
        exact ⟨r, hr.symm⟩
    rw [hα_app]
    convert Scheme.Modules.bijective_smul_tensorPowSection gen_x hbij_gen p W (i ≫ resF (U x))
      using 2
    rw [op_comp, N_pow.presheaf.map_comp, ConcreteCategory.comp_apply]
  exact eqToIso (InvertibleSheaf.pullback_obj_obj F_S L) ≪≫ @asIso _ _ _ _ α hα_iso ≪≫
    eqToIso (InvertibleSheaf.tensorPow_obj L p).symm

end FrobeniusPullbackLineBundle

section DualCancellation

/-- Canonical evaluation isomorphism `(TauCeti.tensorPow L n).obj ⊗ (TauCeti.tensorPow L.dual n).obj ≅ 𝟙_ X.Modules`. -/
def tensorPowDualEvalIso {X : Scheme.{0}} (L : InvertibleSheaf X) :
    (n : ℕ) → (TauCeti.tensorPow L n).obj ⊗ (TauCeti.tensorPow L.dual n).obj ≅ 𝟙_ X.Modules
  | 0 =>
    let eL0 : (TauCeti.tensorPow L 0).obj ≅ 𝟙_ X.Modules :=
      eqToIso ((InvertibleSheaf.tensorPow_obj L 0).trans (TauCeti.tensorPow_zero L.obj))
    let eD0 : (TauCeti.tensorPow L.dual 0).obj ≅ 𝟙_ X.Modules :=
      eqToIso ((InvertibleSheaf.tensorPow_obj L.dual 0).trans (TauCeti.tensorPow_zero L.dual.obj))
    tensorIso eL0 eD0 ≪≫ λ_ (𝟙_ X.Modules)
  | n + 1 =>
    let eL : (TauCeti.tensorPow L (n + 1)).obj ≅ L.obj ⊗ (TauCeti.tensorPow L n).obj :=
      eqToIso ((InvertibleSheaf.tensorPow_obj L (n + 1)).trans
        ((TauCeti.tensorPow_succ L.obj n).trans
          (congrArg (L.obj ⊗ ·) (InvertibleSheaf.tensorPow_obj L n).symm)))
    let eD : (TauCeti.tensorPow L.dual (n + 1)).obj ≅
        L.dual.obj ⊗ (TauCeti.tensorPow L.dual n).obj :=
      eqToIso ((InvertibleSheaf.tensorPow_obj L.dual (n + 1)).trans
        ((TauCeti.tensorPow_succ L.dual.obj n).trans
          (congrArg (L.dual.obj ⊗ ·) (InvertibleSheaf.tensorPow_obj L.dual n).symm)))
    let mid : (L.obj ⊗ (TauCeti.tensorPow L n).obj) ⊗
        (L.dual.obj ⊗ (TauCeti.tensorPow L.dual n).obj) ≅
        (L.obj ⊗ L.dual.obj) ⊗ ((TauCeti.tensorPow L n).obj ⊗ (TauCeti.tensorPow L.dual n).obj) :=
      α_ L.obj (TauCeti.tensorPow L n).obj (L.dual.obj ⊗ (TauCeti.tensorPow L.dual n).obj) ≪≫
        whiskerLeftIso L.obj
          ((α_ (TauCeti.tensorPow L n).obj L.dual.obj (TauCeti.tensorPow L.dual n).obj).symm ≪≫
          whiskerRightIso (β_ (TauCeti.tensorPow L n).obj L.dual.obj)
            (TauCeti.tensorPow L.dual n).obj ≪≫
          α_ L.dual.obj (TauCeti.tensorPow L n).obj (TauCeti.tensorPow L.dual n).obj) ≪≫
        (α_ L.obj L.dual.obj ((TauCeti.tensorPow L n).obj ⊗ (TauCeti.tensorPow L.dual n).obj)).symm
    tensorIso eL eD ≪≫ mid ≪≫
      tensorIso (InvertibleSheaf.evaluationDualIso L) (tensorPowDualEvalIso L n) ≪≫
      λ_ (𝟙_ X.Modules)

/-- Canonical cancellation `L.obj ⊗ (TauCeti.tensorPow L.dual (m + 1)).obj ≅ (TauCeti.tensorPow L.dual m).obj`. -/
def tensorPowCancelOneDualIso {X : Scheme.{0}} (L : InvertibleSheaf X) (m : ℕ) :
    L.obj ⊗ (TauCeti.tensorPow L.dual (m + 1)).obj ≅ (TauCeti.tensorPow L.dual m).obj :=
  let eD : (TauCeti.tensorPow L.dual (m + 1)).obj ≅
      L.dual.obj ⊗ (TauCeti.tensorPow L.dual m).obj :=
    eqToIso ((InvertibleSheaf.tensorPow_obj L.dual (m + 1)).trans
      ((TauCeti.tensorPow_succ L.dual.obj m).trans
        (congrArg (L.dual.obj ⊗ ·) (InvertibleSheaf.tensorPow_obj L.dual m).symm)))
  whiskerLeftIso L.obj eD ≪≫
    (α_ L.obj L.dual.obj (TauCeti.tensorPow L.dual m).obj).symm ≪≫
    whiskerRightIso (InvertibleSheaf.evaluationDualIso L) (TauCeti.tensorPow L.dual m).obj ≪≫
    λ_ (TauCeti.tensorPow L.dual m).obj

end DualCancellation

end Lib.HilbertModularForms.Silliman.HasseOdd
