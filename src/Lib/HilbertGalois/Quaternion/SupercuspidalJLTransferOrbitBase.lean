module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferAway
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeat
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Product decomposition of `K'`, `K₀` and product test functions `defTestFn` / `indefTestFn`

Provides:
- `K_away_inf`, `K_v₀_GL2`, `H_v₀_GL2`, `mem_K'_iff_product`, `mem_K₀_iff_product`,
- `finite_localIntGL_quot_localCongruence`,
- `defTestFn`, `indefTestFn`, `isQuatTestFn_defTestFn`, `isQuatTestFn_indefTestFn`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

def K_away_inf (D_inf : QuatAlg F) (v₀ : New.FinPlace F) (K₀ : Subgroup D_inf.QuatAdelic) :
    Subgroup (quatAwaySubgroup D_inf v₀) :=
  K₀.comap (quatAwaySubgroup D_inf v₀).subtype

def K_v₀_GL2 (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D_inf.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀)) :
    Subgroup (D_inf.atFinPlace v₀)ˣ :=
  (New.localIntGL (Fin 2) v₀).comap (Units.map φ_v₀.toMonoidHom)

def H_v₀_GL2 (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D_inf.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (m : ℕ) : Subgroup (D_inf.atFinPlace v₀)ˣ :=
  (New.localCongruence (Fin 2) v₀ m).comap (Units.map φ_v₀.toMonoidHom)

lemma mem_K'_iff_product (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D_inf.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (K' K₀ : Subgroup D_inf.QuatAdelic) (hK₀_le : K₀ ≤ K')
    (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ φ_v₀) (g : D_inf.QuatAdelic) :
    g ∈ K' ↔ (quatProductEquiv D_inf v₀ g).1 ∈ K_away_inf D_inf v₀ K₀ ∧
      (quatProductEquiv D_inf v₀ g).2 ∈ K_v₀_GL2 D_inf v₀ φ_v₀ := by
  constructor
  · intro hg
    obtain ⟨M, hM⟩ := hmax_v₀.2 g hg
    have hs_mem : D_inf.singleQuatUnit v₀ (D_inf.evalAt v₀ g) ∈ K' := by
      have h1 := hmax_v₀.1 M
      rwa [show Units.map φ_v₀.symm.toMonoidHom
          (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) M) =
          D_inf.evalAt v₀ g from by rw [hM]; exact Units.ext (by simp)] at h1
    have haway : (quatProductEquiv D_inf v₀ g).1.1 ∈ K₀ :=
      hK'_away _ (K'.mul_mem hg (K'.inv_mem hs_mem)) (by
        change D_inf.evalAt v₀ (g * (D_inf.singleQuatUnit v₀ (D_inf.evalAt v₀ g))⁻¹) = 1
        rw [map_mul, map_inv, evalAt_singleQuatUnit_eq', mul_inv_cancel])
    refine ⟨haway, ?_⟩
    change Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ g) ∈ New.localIntGL (Fin 2) v₀
    rw [← hM]; exact New.mem_intGL.mpr ⟨fun i j ↦ (M.1 i j).property, fun i j ↦ (M.inv i j).property⟩
  · rintro ⟨ha, hv⟩
    let gv₀ := Units.map φ_v₀.toMonoidHom (quatProductEquiv D_inf v₀ g).2
    obtain ⟨M_val, M_inv⟩ := New.mem_intGL.mp (show gv₀ ∈ New.localIntGL (Fin 2) v₀ from hv)
    let A : Matrix (Fin 2) (Fin 2) (New.LocInt v₀) := fun i j ↦ ⟨gv₀.val i j, M_val i j⟩
    let B : Matrix (Fin 2) (Fin 2) (New.LocInt v₀) := fun i j ↦ ⟨gv₀.inv i j, M_inv i j⟩
    let M : GL (Fin 2) (New.LocInt v₀) :=
      { val := A
        inv := B
        val_inv := Matrix.ext fun i j ↦ by
          rw [Matrix.mul_apply, Matrix.one_apply]
          apply Subtype.ext
          have h := congrFun (congrFun (Units.val_inv gv₀) i) j
          simp only [Matrix.mul_apply, Matrix.one_apply] at h
          by_cases hij : i = j <;> simpa [A, B, hij] using h
        inv_val := Matrix.ext fun i j ↦ by
          rw [Matrix.mul_apply, Matrix.one_apply]
          apply Subtype.ext
          have h := congrFun (congrFun (Units.inv_val gv₀) i) j
          simp only [Matrix.mul_apply, Matrix.one_apply] at h
          by_cases hij : i = j <;> simpa [A, B, hij] using h }
    have hs : D_inf.singleQuatUnit v₀ (D_inf.evalAt v₀ g) ∈ K' := by
      have h1 := hmax_v₀.1 M
      rwa [show Units.map φ_v₀.symm.toMonoidHom
          (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v₀) (New.LocField v₀)) M) =
          D_inf.evalAt v₀ g from Units.ext (φ_v₀.symm_apply_apply _)] at h1
    have hg_eq : g = (quatProductEquiv D_inf v₀ g).1.1 * D_inf.singleQuatUnit v₀ (D_inf.evalAt v₀ g) :=
      ((quatProductEquiv D_inf v₀).left_inv g).symm
    rw [hg_eq]; exact K'.mul_mem (hK₀_le ha) hs

lemma mem_K₀_iff_product (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D_inf.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (m : ℕ) (K' K₀ : Subgroup D_inf.QuatAdelic) (hK₀_le : K₀ ≤ K')
    (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ φ_v₀) (g : D_inf.QuatAdelic) :
    g ∈ K₀ ↔ (quatProductEquiv D_inf v₀ g).1 ∈ K_away_inf D_inf v₀ K₀ ∧
      (quatProductEquiv D_inf v₀ g).2 ∈ H_v₀_GL2 D_inf v₀ φ_v₀ m := by
  constructor
  · intro hg
    have hg' := (mem_K'_iff_product D_inf v₀ φ_v₀ K' K₀ hK₀_le hK'_away hmax_v₀ g).mp (hK₀_le hg)
    exact ⟨hg'.1, (hK₀_char g (hK₀_le hg)).mp hg⟩
  · rintro ⟨ha, hv⟩
    have hm_le : H_v₀_GL2 D_inf v₀ φ_v₀ m ≤ K_v₀_GL2 D_inf v₀ φ_v₀ := fun x hx ↦
      (New.mem_localCongruence.mp hx).1
    have hg' := (mem_K'_iff_product D_inf v₀ φ_v₀ K' K₀ hK₀_le hK'_away hmax_v₀ g).mpr ⟨ha, hm_le hv⟩
    exact (hK₀_char g hg').mpr hv

lemma finite_localIntGL_quot_localCongruence (v₀ : New.FinPlace F) (m : ℕ) :
    Finite (New.localIntGL (Fin 2) v₀ ⧸
      (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀)) := by
  have : CompactSpace (New.localIntGL (Fin 2) v₀) :=
    isCompact_iff_compactSpace.mp (New.isCompact_localIntGL (n := Fin 2) v₀)
  exact Subgroup.quotient_finite_of_isOpen _ (New.isOpen_localCongruence.preimage continuous_subtypeVal)

def defTestFn (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D_inf.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (φ_away : quatAwaySubgroup D_inf v₀ → ℂ) (f_v₀ : GL (Fin 2) (New.LocField v₀) → ℂ)
    (g : D_inf.QuatAdelic) : ℂ :=
  φ_away (quatProductEquiv D_inf v₀ g).1 * f_v₀ (Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ g))

def indefTestFn {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀)
    (φ_away : quatAwaySubgroup D_inf v₀ → ℂ) (f_Div : (D_v₀.atFinPlace v₀)ˣ → ℂ)
    (g : D_v₀.QuatAdelic) : ℂ :=
  φ_away (iso.toMulEquiv.symm (quatProductEquiv D_v₀ v₀ g).1) * f_Div (D_v₀.evalAt v₀ g)

lemma isQuatTestFn_defTestFn (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D_inf.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (m : ℕ) (K' K₀ : Subgroup D_inf.QuatAdelic) (hK₀_le : K₀ ≤ K')
    (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ φ_v₀)
    {φ_away : quatAwaySubgroup D_inf v₀ → ℂ}
    (haway_l : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (u * x) = φ_away x)
    (haway_r : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (x * u) = φ_away x)
    (haway_fin : Set.Finite {q : quatAwaySubgroup D_inf v₀ ⧸ K_away_inf D_inf v₀ K₀ | φ_away q.out ≠ 0})
    {f_v₀ : GL (Fin 2) (New.LocField v₀) → ℂ}
    (hv₀_supp : ∀ x, f_v₀ x ≠ 0 → x ∈ New.localIntGL (Fin 2) v₀)
    (hv₀_biinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ x, f_v₀ (u * x) = f_v₀ x ∧ f_v₀ (x * u) = f_v₀ x) :
    IsQuatTestFn D_inf K₀ (defTestFn D_inf v₀ φ_v₀ φ_away f_v₀) := by
  have hm := mem_K₀_iff_product D_inf v₀ φ_v₀ m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀
  refine ⟨fun u hu g ↦ ?_, fun u hu g ↦ ?_, ?_⟩
  · obtain ⟨hua, huv⟩ := (hm u).mp hu
    change Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m at huv
    simp only [defTestFn, map_mul, Prod.fst_mul, haway_l _ hua]
    rw [(hv₀_biinv _ huv _).1]
  · obtain ⟨hua, huv⟩ := (hm u).mp hu
    change Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ u) ∈ New.localCongruence (Fin 2) v₀ m at huv
    simp only [defTestFn, map_mul, Prod.fst_mul, haway_r _ hua]
    rw [(hv₀_biinv _ huv _).2]
  · let Q₂ := New.localIntGL (Fin 2) v₀ ⧸
      (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀)
    have _ : Finite Q₂ := finite_localIntGL_quot_localCongruence v₀ m
    let pair (q : D_inf.QuatAdelic ⧸ K₀) :
        (quatAwaySubgroup D_inf v₀ ⧸ K_away_inf D_inf v₀ K₀) × Option Q₂ :=
      (QuotientGroup.mk (quatProductEquiv D_inf v₀ q.out).1,
        if h : Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ q.out) ∈ New.localIntGL (Fin 2) v₀ then
          some (QuotientGroup.mk ⟨_, h⟩) else none)
    have hinj : ∀ q₁ q₂, defTestFn D_inf v₀ φ_v₀ φ_away f_v₀ q₁.out ≠ 0 →
        pair q₁ = pair q₂ → q₁ = q₂ := fun q₁ q₂ hne heq ↦ by
      have h12 := mul_ne_zero_iff.mp hne
      have hv1 : Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ q₁.out) ∈ New.localIntGL (Fin 2) v₀ :=
        hv₀_supp _ h12.2
      have hfst : ((quatProductEquiv D_inf v₀ q₂.out).1)⁻¹ * (quatProductEquiv D_inf v₀ q₁.out).1 ∈
          K_away_inf D_inf v₀ K₀ := QuotientGroup.eq.mp (congrArg Prod.fst heq).symm
      have hsnd := congrArg Prod.snd heq
      dsimp only [pair] at hsnd
      simp only [hv1, ↓reduceDIte] at hsnd
      split_ifs at hsnd with hv2
      · have hs2 : ((⟨_, hv2⟩ : New.localIntGL (Fin 2) v₀)⁻¹ * ⟨_, hv1⟩) ∈
            (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀) :=
          QuotientGroup.eq.mp (Option.some.inj hsnd).symm
        symm
        refine (QuotientGroup.out_eq' q₂).symm.trans ((QuotientGroup.eq.mpr ((hm _).mpr ⟨?_, ?_⟩)).trans
          (QuotientGroup.out_eq' q₁))
        · simpa [map_mul, map_inv] using hfst
        · change Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ (q₂.out⁻¹ * q₁.out)) ∈
            New.localCongruence (Fin 2) v₀ m
          rw [map_mul, map_inv, map_mul, map_inv]
          exact hs2
    refine Set.Finite.of_finite_image (f := pair) ?_ fun q₁ hq₁ q₂ hq₂ heq ↦ hinj q₁ q₂ hq₁ heq
    have hsub : pair '' {q | defTestFn D_inf v₀ φ_v₀ φ_away f_v₀ q.out ≠ 0} ⊆
        {r | φ_away r.out ≠ 0} ×ˢ (some '' Set.univ) := by
      rintro _ ⟨q, hq, rfl⟩
      have h12 := mul_ne_zero_iff.mp hq
      have hfst : φ_away (QuotientGroup.mk (s := K_away_inf D_inf v₀ K₀)
          (quatProductEquiv D_inf v₀ q.out).1).out ≠ 0 := by
        obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (K_away_inf D_inf v₀ K₀) (quatProductEquiv D_inf v₀ q.out).1
        rw [hu, haway_r u u.2]; exact h12.1
      have hv1 := hv₀_supp _ h12.2
      exact ⟨hfst, QuotientGroup.mk ⟨_, hv1⟩, Set.mem_univ _, by simp only [pair, hv1, ↓reduceDIte]⟩
    exact (haway_fin.prod (Set.toFinite (some '' Set.univ))).subset hsub

lemma isQuatTestFn_indefTestFn {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀) (𝒪₀ : D_v₀.QuatOrder) (m : ℕ)
    {φ_away : quatAwaySubgroup D_inf v₀ → ℂ}
    (haway_l : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (u * x) = φ_away x)
    (haway_r : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (x * u) = φ_away x)
    (haway_fin : Set.Finite {q : quatAwaySubgroup D_inf v₀ ⧸ K_away_inf D_inf v₀ K₀ | φ_away q.out ≠ 0})
    {f_Div : (D_v₀.atFinPlace v₀)ˣ → ℂ}
    (hdiv_supp : ∀ x, f_Div x ≠ 0 → x ∈ divOrderUnits D_v₀ 𝒪₀ v₀)
    (hdiv_biinv : ∀ u ∈ divCongruence D_v₀ 𝒪₀ v₀ m, ∀ x, f_Div (u * x) = f_Div x ∧ f_Div (x * u) = f_Div x) :
    IsQuatTestFn D_v₀ (indefLevelSubgroup iso 𝒪₀ m) (indefTestFn iso φ_away f_Div) := by
  refine ⟨fun u ⟨hua, huv⟩ g ↦ ?_, fun u ⟨hua, huv⟩ g ↦ ?_, ?_⟩
  · obtain ⟨x, hx, hxu⟩ := hua
    change iso.toMulEquiv x = (quatProductEquiv D_v₀ v₀ u).1 at hxu
    change D_v₀.evalAt v₀ u ∈ divCongruence D_v₀ 𝒪₀ v₀ m at huv
    simp only [indefTestFn, map_mul, Prod.fst_mul]
    rw [← hxu, MulEquiv.symm_apply_apply, haway_l _ hx, (hdiv_biinv _ huv _).1]
  · obtain ⟨x, hx, hxu⟩ := hua
    change iso.toMulEquiv x = (quatProductEquiv D_v₀ v₀ u).1 at hxu
    change D_v₀.evalAt v₀ u ∈ divCongruence D_v₀ 𝒪₀ v₀ m at huv
    simp only [indefTestFn, map_mul, Prod.fst_mul]
    rw [← hxu, MulEquiv.symm_apply_apply, haway_r _ hx, (hdiv_biinv _ huv _).2]
  · let Q₂ := divOrderUnits D_v₀ 𝒪₀ v₀ ⧸ (divCongruence D_v₀ 𝒪₀ v₀ m).subgroupOf (divOrderUnits D_v₀ 𝒪₀ v₀)
    have _ : Finite Q₂ := (isOpen_and_isCompact_divCongruence D_v₀ 𝒪₀ v₀ m).2.2
    let pair (q : D_v₀.QuatAdelic ⧸ indefLevelSubgroup iso 𝒪₀ m) :
        (quatAwaySubgroup D_inf v₀ ⧸ K_away_inf D_inf v₀ K₀) × Option Q₂ :=
      (QuotientGroup.mk (iso.toMulEquiv.symm (quatProductEquiv D_v₀ v₀ q.out).1),
        if h : D_v₀.evalAt v₀ q.out ∈ divOrderUnits D_v₀ 𝒪₀ v₀ then
          some (QuotientGroup.mk ⟨_, h⟩) else none)
    refine Set.Finite.of_finite_image (f := pair) ?_ fun q₁ hq₁ q₂ hq₂ heq ↦ by
      have h12 := mul_ne_zero_iff.mp hq₁
      have hv1 := hdiv_supp _ h12.2
      have hfst : (iso.toMulEquiv.symm (quatProductEquiv D_v₀ v₀ q₂.out).1)⁻¹ *
          iso.toMulEquiv.symm (quatProductEquiv D_v₀ v₀ q₁.out).1 ∈ K_away_inf D_inf v₀ K₀ :=
        QuotientGroup.eq.mp (congrArg Prod.fst heq).symm
      have hsnd := congrArg Prod.snd heq
      dsimp only [pair] at hsnd
      simp only [hv1, ↓reduceDIte] at hsnd
      split_ifs at hsnd with hv2
      · have hs2 := QuotientGroup.eq.mp (Option.some.inj hsnd).symm
        symm
        refine (QuotientGroup.out_eq' q₂).symm.trans ((QuotientGroup.eq.mpr ?_).trans
          (QuotientGroup.out_eq' q₁))
        refine ⟨⟨_, hfst, ?_⟩, ?_⟩
        · simp [map_mul, map_inv]
        · change D_v₀.evalAt v₀ (q₂.out⁻¹ * q₁.out) ∈ divCongruence D_v₀ 𝒪₀ v₀ m
          rw [map_mul, map_inv]
          exact hs2
    have hsub : pair '' {q | indefTestFn iso φ_away f_Div q.out ≠ 0} ⊆
        {r | φ_away r.out ≠ 0} ×ˢ (some '' Set.univ) := by
      rintro _ ⟨q, hq, rfl⟩
      have h12 := mul_ne_zero_iff.mp hq
      have hfst : φ_away (QuotientGroup.mk (s := K_away_inf D_inf v₀ K₀)
          (iso.toMulEquiv.symm (quatProductEquiv D_v₀ v₀ q.out).1)).out ≠ 0 := by
        obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (K_away_inf D_inf v₀ K₀)
          (iso.toMulEquiv.symm (quatProductEquiv D_v₀ v₀ q.out).1)
        rw [hu, haway_r u u.2]; exact h12.1
      have hv1 := hdiv_supp _ h12.2
      exact ⟨hfst, QuotientGroup.mk ⟨_, hv1⟩, Set.mem_univ _, by simp only [pair, hv1, ↓reduceDIte]⟩
    exact (haway_fin.prod (Set.toFinite (some '' Set.univ))).subset hsub

end Lib.HilbertGalois.SJL