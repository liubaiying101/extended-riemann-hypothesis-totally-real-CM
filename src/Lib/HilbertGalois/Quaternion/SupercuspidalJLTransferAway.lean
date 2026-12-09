module

public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Quaternion.QuatCuspidalDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferProduct
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferAlign
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferConic
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferLocal

/-!
# Away-from-`v₀` topological isomorphism `D_∞^{v₀} ≃* D_{v₀}^{v₀}` and `K_indef` construction

Provides:
- `AwayConjIso` and `exists_awayConjIso`,
- `indefAwaySubgroup`, `indefLevelSubgroup` (`K_indef`),
- `indefLevel_le_adelicOrderUnits` and `isMaximalCompactAt_indefLevel`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

/-- Homeomorphic away-from-`v₀` isomorphism `D_∞^{v₀} ≃* D_{v₀}^{v₀}` aligning maximal compact
components outside `S ∪ {v₀}` and conjugating `K₀` into `GL₂(𝓞_w)` inside `S \ {v₀}`. -/
structure AwayConjIso (D_inf D_v₀ : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (S : Finset (New.FinPlace F)) (K₀ : Subgroup D_inf.QuatAdelic) where
  toMulEquiv : quatAwaySubgroup D_inf v₀ ≃* quatAwaySubgroup D_v₀ v₀
  isHomeomorph : IsHomeomorph toMulEquiv
  conjMat : ∀ w : New.FinPlace F, w ∈ S → w ≠ v₀ → GL (Fin 2) (New.LocField w)
  conj_mem_intGL : ∀ (w : New.FinPlace F) (hwS : w ∈ S) (hw : w ≠ v₀) (k : D_inf.QuatAdelic),
    k ∈ K₀ →
      (conjMat w hwS hw)⁻¹ * Units.map (φ_inf w).toMonoidHom (D_inf.evalAt w k) * conjMat w hwS hw ∈
        New.localIntGL (Fin 2) w
  map_evalAt_notMem : ∀ (w : New.FinPlace F) (hw : w ≠ v₀) (_ : w ∉ S)
      (x : quatAwaySubgroup D_inf v₀),
    Units.map (φ_indef w hw).toMonoidHom (D_v₀.evalAt w (toMulEquiv x).1) =
      Units.map (φ_inf w).toMonoidHom (D_inf.evalAt w x.1)
  map_evalAt_mem : ∀ (w : New.FinPlace F) (hwS : w ∈ S) (hw : w ≠ v₀)
      (x : quatAwaySubgroup D_inf v₀),
    Units.map (φ_indef w hw).toMonoidHom (D_v₀.evalAt w (toMulEquiv x).1) =
      (conjMat w hwS hw)⁻¹ * Units.map (φ_inf w).toMonoidHom (D_inf.evalAt w x.1) *
        conjMat w hwS hw

/-- Constructs `AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀`. -/
theorem exists_awayConjIso (D_inf D_v₀ : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (hsplit_v₀ : ∀ w : New.FinPlace F, w ≠ v₀ → D_v₀.IsSplitAtFinPlace w)
    (𝒪₀ : D_v₀.QuatOrder)
    (φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (halign : ∀ (w : New.FinPlace F) (hw : w ≠ v₀) (x : D_v₀.atFinPlace w),
      x ∈ D_v₀.localOrder 𝒪₀ w ↔
        ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt w),
          M.map (algebraMap (New.LocInt w) (New.LocField w)) = φ_indef w hw x)
    (S : Finset (New.FinPlace F)) (K₀ : Subgroup D_inf.QuatAdelic)
    (hK₀_open : IsOpen (K₀ : Set D_inf.QuatAdelic))
    (hK₀_cpt : IsCompact (K₀ : Set D_inf.QuatAdelic))
    (hmax : ∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → IsMaximalCompactAt D_inf K₀ w (φ_inf w)) :
    Nonempty (AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀) := by
  classical
  let _ := isTopologicalRing_adelicRing D_inf
  obtain ⟨iso_inf⟩ := exists_awaySplitIso_ramAt_one D_inf v₀ fun w _ ↦ ⟨φ_inf w⟩
  obtain ⟨iso_indef⟩ := exists_awaySplitIso_ramAt_one D_v₀ v₀ hsplit_v₀
  let K_away_inf : Subgroup (quatAwaySubgroup D_inf v₀) := K₀.comap (quatAwaySubgroup D_inf v₀).subtype
  obtain ⟨hKai_open, _⟩ := isOpen_and_isCompact_awayComap hK₀_open hK₀_cpt
  obtain ⟨U_inf, hU_inf⟩ := exists_gl2_align D_inf v₀ (fun w _ ↦ φ_inf w) iso_inf.localSplit
    K_away_inf hKai_open iso_inf.toMulEquiv iso_inf.isHomeomorph iso_inf.map_evalAt S
    fun w hw hwS u hu ↦ (hmax w hw hwS).2 u.1 hu
  let K_away_indef : Subgroup (quatAwaySubgroup D_v₀ v₀) :=
    (D_v₀.adelicOrderUnits 𝒪₀).comap (quatAwaySubgroup D_v₀ v₀).subtype
  obtain ⟨hKa0_open, _⟩ := isOpen_and_isCompact_awayComap
    (D_v₀.isOpen_adelicOrderUnits 𝒪₀) (D_v₀.isCompact_adelicOrderUnits 𝒪₀)
  obtain ⟨U_indef, hU_indef⟩ := exists_gl2_align D_v₀ v₀ φ_indef iso_indef.localSplit
    K_away_indef hKa0_open iso_indef.toMulEquiv iso_indef.isHomeomorph iso_indef.map_evalAt ∅
    fun w hw _ u hu ↦ by
      have huw := hu w
      obtain ⟨M₁, hM₁⟩ := (halign w hw (D_v₀.evalAt w u.1).1).mp huw.1
      obtain ⟨M₂, hM₂⟩ := (halign w hw (D_v₀.evalAt w u.1).inv).mp huw.2
      have hinj : Function.Injective (algebraMap (New.LocInt w) (New.LocField w)) := Subtype.coe_injective
      have hm12 : M₁ * M₂ = 1 := Matrix.ext fun i j ↦ hinj <| congrFun (congrFun (by
        rw [Matrix.map_mul, hM₁, hM₂, ← map_mul, (D_v₀.evalAt w u.1).val_inv, map_one,
          Matrix.map_one _ (map_zero _) (map_one _)]
        : (M₁ * M₂).map (algebraMap (New.LocInt w) (New.LocField w)) =
          (1 : Matrix (Fin 2) (Fin 2) (New.LocInt w)).map (algebraMap (New.LocInt w) (New.LocField w))) i) j
      have hm21 : M₂ * M₁ = 1 := Matrix.ext fun i j ↦ hinj <| congrFun (congrFun (by
        rw [Matrix.map_mul, hM₂, hM₁, ← map_mul, (D_v₀.evalAt w u.1).inv_val, map_one,
          Matrix.map_one _ (map_zero _) (map_one _)]
        : (M₂ * M₁).map (algebraMap (New.LocInt w) (New.LocField w)) =
          (1 : Matrix (Fin 2) (Fin 2) (New.LocInt w)).map (algebraMap (New.LocInt w) (New.LocField w))) i) j
      exact ⟨⟨M₁, M₂, hm12, hm21⟩, Units.ext hM₁⟩
  let e_inf : quatAwaySubgroup D_inf v₀ ≃* gl2AwaySubgroup v₀ :=
    iso_inf.toMulEquiv.trans (MulAut.conj U_inf)
  let e_indef : quatAwaySubgroup D_v₀ v₀ ≃* gl2AwaySubgroup v₀ :=
    iso_indef.toMulEquiv.trans (MulAut.conj U_indef)
  have he_inf_eval (w : New.FinPlace F) (hw : w ≠ v₀) (x : quatAwaySubgroup D_inf v₀) :
      (e_inf x).1.map (New.evalAt w) = Units.map (φ_inf w).toMonoidHom (D_inf.evalAt w x.1) := by
    simp only [e_inf, MulEquiv.trans_apply, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv,
      map_mul, map_inv]
    exact hU_inf w hw x
  have he_indef_eval (w : New.FinPlace F) (hw : w ≠ v₀) (y : quatAwaySubgroup D_v₀ v₀) :
      (e_indef y).1.map (New.evalAt w) = Units.map (φ_indef w hw).toMonoidHom (D_v₀.evalAt w y.1) := by
    simp only [e_indef, MulEquiv.trans_apply, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv,
      map_mul, map_inv]
    exact hU_indef w hw y
  have hconj_S (w : New.FinPlace F) (_ : w ∈ S) (_ : w ≠ v₀) :
      ∃ g_S : GL (Fin 2) (New.LocField w),
        ∀ k ∈ K₀, g_S⁻¹ * Units.map (φ_inf w).toMonoidHom (D_inf.evalAt w k) * g_S ∈
          New.localIntGL (Fin 2) w := by
    let _ : TopologicalSpace (D_inf.atFinPlace w) := instTopologicalSpaceQuat
    let f_w : D_inf.QuatAdelic →* GL (Fin 2) (New.LocField w) :=
      (Units.map (φ_inf w).toMonoidHom).comp (D_inf.evalAt w)
    have hf_cont : Continuous f_w :=
      (Continuous.units_map (φ_inf w).toMonoidHom
        (continuous_algEquiv_mat D_inf w (φ_inf w)).1).comp (continuous_evalAt_quat D_inf w)
    obtain ⟨g_S, hg_S⟩ := exists_conj_localIntGL_of_isCompact w (K₀.map f_w) (hK₀_cpt.image hf_cont)
    exact ⟨g_S, fun k hk ↦ hg_S _ ⟨k, hk, rfl⟩⟩
  choose g_S hg_S using hconj_S
  let g_fn : ∀ w : New.FinPlace F, GL (Fin 2) (New.LocField w) := fun w ↦
    if hw : w = v₀ then 1
    else if hwS : w ∈ S then (g_S w hwS hw)⁻¹
    else 1
  have hg_cofin : ∀ᶠ w in Filter.cofinite, g_fn w ∈ New.localIntGL (Fin 2) w := by
    refine Filter.eventually_cofinite.mpr (S.finite_toSet.subset fun w hw ↦ ?_)
    by_contra hwS; apply hw
    dsimp [g_fn]
    split_ifs with h1 h2
    · exact (New.localIntGL (Fin 2) w).one_mem
    · exact absurd h2 hwS
    · exact (New.localIntGL (Fin 2) w).one_mem
  obtain ⟨g_away₀, hg_away₀⟩ := gl2OfLocal g_fn hg_cofin
  let g_away : gl2AwaySubgroup v₀ :=
    ⟨g_away₀, by change g_away₀.map (New.evalAt v₀) = 1; rw [hg_away₀ v₀]; simp [g_fn]⟩
  let toM : quatAwaySubgroup D_inf v₀ ≃* quatAwaySubgroup D_v₀ v₀ :=
    (e_inf.trans (MulAut.conj g_away)).trans e_indef.symm
  have he_inf_hom : IsHomeomorph e_inf :=
    isHomeomorph_trans iso_inf.isHomeomorph
      ((isHomeomorph_iff_homeomorph _).mpr ⟨continuous_const.mul continuous_id |>.mul continuous_const,
        continuous_const.mul continuous_id |>.mul continuous_const⟩)
  have he_indef_hom : IsHomeomorph e_indef :=
    isHomeomorph_trans iso_indef.isHomeomorph
      ((isHomeomorph_iff_homeomorph _).mpr ⟨continuous_const.mul continuous_id |>.mul continuous_const,
        continuous_const.mul continuous_id |>.mul continuous_const⟩)
  have hconj_hom : IsHomeomorph (MulAut.conj g_away).toEquiv :=
    (isHomeomorph_iff_homeomorph _).mpr ⟨continuous_const.mul continuous_id |>.mul continuous_const,
      continuous_const.mul continuous_id |>.mul continuous_const⟩
  refine ⟨⟨toM, isHomeomorph_trans (isHomeomorph_trans he_inf_hom hconj_hom) (isHomeomorph_symm he_indef_hom),
    g_S, hg_S, fun w hw hwS x ↦ ?_, fun w hwS hw x ↦ ?_⟩⟩
  · rw [← he_indef_eval w hw (toM x)]
    have heq : e_indef (toM x) = MulAut.conj g_away (e_inf x) := e_indef.apply_symm_apply _
    rw [heq, MulAut.conj_apply]
    change (g_away₀.map (New.evalAt w)) * ((e_inf x).1.map (New.evalAt w)) *
        (g_away₀.map (New.evalAt w))⁻¹ = _
    simp only [hg_away₀ w, g_fn, hw, ↓reduceDIte, hwS, inv_one, one_mul, mul_one]
    exact he_inf_eval w hw x
  · rw [← he_indef_eval w hw (toM x)]
    have heq : e_indef (toM x) = MulAut.conj g_away (e_inf x) := e_indef.apply_symm_apply _
    rw [heq, MulAut.conj_apply]
    change (g_away₀.map (New.evalAt w)) * ((e_inf x).1.map (New.evalAt w)) *
        (g_away₀.map (New.evalAt w))⁻¹ = _
    simp only [hg_away₀ w, g_fn, hw, ↓reduceDIte, hwS, inv_inv]
    rw [he_inf_eval w hw x]

/-- Away-from-`v₀` subgroup of `K_indef` transported from `K₀` along `iso`. -/
def indefAwaySubgroup {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀) :
    Subgroup (quatAwaySubgroup D_v₀ v₀) :=
  (K₀.comap (quatAwaySubgroup D_inf v₀).subtype).map iso.toMulEquiv.toMonoidHom

/-- Indefinite level subgroup `K_indef ≤ D_{v₀}ˣ(𝔸ᶠ)` matching `K₀` away from `v₀` and equal to
`divCongruence D_{v₀} 𝒪₀ v₀ m` at `v₀`. -/
def indefLevelSubgroup {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    (𝒪₀ : D_v₀.QuatOrder) (m : ℕ) : Subgroup D_v₀.QuatAdelic :=
  ((indefAwaySubgroup iso).prod (divCongruence D_v₀ 𝒪₀ v₀ m)).comap (quatProductEquiv D_v₀ v₀).toMonoidHom

theorem indefLevel_le_adelicOrderUnits {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    (𝒪₀ : D_v₀.QuatOrder) (m : ℕ)
    (halign : ∀ (w : New.FinPlace F) (hw : w ≠ v₀) (x : D_v₀.atFinPlace w),
      x ∈ D_v₀.localOrder 𝒪₀ w ↔
        ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt w),
          M.map (algebraMap (New.LocInt w) (New.LocField w)) = φ_indef w hw x)
    (hmax : ∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → IsMaximalCompactAt D_inf K₀ w (φ_inf w)) :
    indefLevelSubgroup iso 𝒪₀ m ≤ D_v₀.adelicOrderUnits 𝒪₀ := by
  intro g hg w
  obtain ⟨⟨x, hxK, hxq⟩, hgv⟩ := hg
  by_cases hw : w = v₀
  · subst hw
    exact hgv.1
  · have hgv_eq : D_v₀.evalAt w g = D_v₀.evalAt w (iso.toMulEquiv x).1 := by
      have hg_prod : g = (quatProductEquiv D_v₀ v₀ g).1.1 * D_v₀.singleQuatUnit v₀ (quatProductEquiv D_v₀ v₀ g).2 :=
        ((quatProductEquiv D_v₀ v₀).left_inv g).symm
      conv_lhs => rw [hg_prod]
      rw [map_mul, evalAt_singleQuatUnit_ne'' D_v₀ hw, mul_one,
        ← (show iso.toMulEquiv x = (quatProductEquiv D_v₀ v₀ g).1 from hxq)]
    have hloc_int : Units.map (φ_indef w hw).toMonoidHom (D_v₀.evalAt w g) ∈ New.localIntGL (Fin 2) w := by
      rw [hgv_eq]
      by_cases hwS : w ∈ S
      · rw [iso.map_evalAt_mem w hwS hw x]
        exact iso.conj_mem_intGL w hwS hw x.1 hxK
      · rw [iso.map_evalAt_notMem w hw hwS x]
        obtain ⟨M, hM⟩ := (hmax w hw hwS).2 x.1 hxK
        rw [← hM]
        exact New.mem_intGL.mpr ⟨fun i j ↦ (M.1 i j).property, fun i j ↦ (M.inv i j).property⟩
    have hm := New.mem_intGL.mp hloc_int
    refine ⟨(halign w hw _).mpr ⟨fun i j ↦ ⟨_, hm.1 i j⟩, rfl⟩,
      (halign w hw _).mpr ⟨fun i j ↦ ⟨_, hm.2 i j⟩, rfl⟩⟩

theorem isMaximalCompactAt_indefLevel {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    (𝒪₀ : D_v₀.QuatOrder) (m : ℕ)
    (hmax : ∀ w : New.FinPlace F, w ≠ v₀ → w ∉ S → IsMaximalCompactAt D_inf K₀ w (φ_inf w))
    (w : New.FinPlace F) (hw : w ≠ v₀) (hwS : w ∉ S) :
    IsMaximalCompactAt D_v₀ (indefLevelSubgroup iso 𝒪₀ m) w (φ_indef w hw) := by
  refine ⟨fun M ↦ ?_, fun k hk ↦ ?_⟩
  · let u_inf_raw := D_inf.singleQuatUnit w
      (Units.map (φ_inf w).symm.toMonoidHom
        (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt w) (New.LocField w)) M))
    have hu_mem : u_inf_raw ∈ K₀ := (hmax w hw hwS).1 M
    let u_inf : quatAwaySubgroup D_inf v₀ :=
      ⟨u_inf_raw, evalAt_singleQuatUnit_ne'' D_inf hw.symm _⟩
    let u_indef := iso.toMulEquiv u_inf
    let y_indef := Units.map (φ_indef w hw).symm.toMonoidHom
      (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt w) (New.LocField w)) M)
    have hu_eq : u_indef.1 = D_v₀.singleQuatUnit w y_indef := by
      apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> (apply FiniteAdeleRing.ext F; intro w')
      all_goals
        have hw'_eq : D_v₀.evalAt w' u_indef.1 = D_v₀.evalAt w' (D_v₀.singleQuatUnit w y_indef) := by
          by_cases h1 : w' = v₀
          · rw [h1]; exact Eq.trans u_indef.2 (evalAt_singleQuatUnit_ne'' D_v₀ hw.symm _).symm
          · apply Units.map_injective (f := (φ_indef w' h1).toMonoidHom) (φ_indef w' h1).injective
            by_cases hw'S : w' ∈ S
            · rw [iso.map_evalAt_mem w' hw'S h1 u_inf]
              have hne : w' ≠ w := fun h ↦ hwS (h ▸ hw'S)
              simp [u_inf, u_inf_raw, evalAt_singleQuatUnit_ne'' D_inf hne,
                evalAt_singleQuatUnit_ne'' D_v₀ hne]
            · rw [iso.map_evalAt_notMem w' h1 hw'S u_inf]
              by_cases hww' : w' = w
              · subst hww'; rw [evalAt_singleQuatUnit_eq', evalAt_singleQuatUnit_eq']
                apply Units.ext; ext i j; simp [y_indef]
              · simp [u_inf, u_inf_raw, evalAt_singleQuatUnit_ne'' D_inf hww',
                  evalAt_singleQuatUnit_ne'' D_v₀ hww']
        first
          | exact congrArg QuaternionAlgebra.re (congrArg Units.val hw'_eq)
          | exact congrArg QuaternionAlgebra.imI (congrArg Units.val hw'_eq)
          | exact congrArg QuaternionAlgebra.imJ (congrArg Units.val hw'_eq)
          | exact congrArg QuaternionAlgebra.imK (congrArg Units.val hw'_eq)
    rw [← hu_eq]
    refine ⟨⟨u_inf, hu_mem, ?_⟩, ?_⟩
    · apply Subtype.ext; change u_indef.1 = (quatProductEquiv D_v₀ v₀ u_indef.1).1.1
      simp [quatProductEquiv, show D_v₀.evalAt v₀ u_indef.1 = 1 from u_indef.2]
    · change D_v₀.evalAt v₀ u_indef.1 ∈ divCongruence D_v₀ 𝒪₀ v₀ m
      rw [u_indef.2]; exact (divCongruence D_v₀ 𝒪₀ v₀ m).one_mem
  · obtain ⟨⟨x, hxK, hxq⟩, _⟩ := hk
    have hke : D_v₀.evalAt w k = D_v₀.evalAt w (iso.toMulEquiv x).1 := by
      have hk_prod : k = (quatProductEquiv D_v₀ v₀ k).1.1 * D_v₀.singleQuatUnit v₀ (quatProductEquiv D_v₀ v₀ k).2 :=
        ((quatProductEquiv D_v₀ v₀).left_inv k).symm
      conv_lhs => rw [hk_prod]
      rw [map_mul, evalAt_singleQuatUnit_ne'' D_v₀ hw, mul_one,
        ← (show iso.toMulEquiv x = (quatProductEquiv D_v₀ v₀ k).1 from hxq)]
    rw [hke]
    obtain ⟨M, hM⟩ := (hmax w hw hwS).2 x.1 hxK
    refine ⟨M, ?_⟩
    rw [hM]; exact (iso.map_evalAt_notMem w hw hwS x).symm

end Lib.HilbertGalois.SJL
