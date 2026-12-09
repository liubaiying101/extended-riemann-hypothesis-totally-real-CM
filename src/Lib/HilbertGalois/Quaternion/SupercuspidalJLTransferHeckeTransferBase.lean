module

public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeDefs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Lib.General.LinearAlgebra.Eigenvalues
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeAway
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeConv
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfDefBase
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Linear-algebraic and adelic Hecke transfer helpers

Provides:
- `isLocalProductAt_of_isMaximalCompactAt`,
- `isQuatTestFn_defTestFn'` and `isQuatTestFn_indefTestFn'`,
- `grpConv_awayHeckeS_comm` and `awayDiagS_eigenvalue_ne_zero`,
- Word-product trace/commutativity helpers and the idempotent-projected trace formula
  `trace_proj_centerKill_ne_zero`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
  Module Submodule LinearMap
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

lemma isQuatTestFn_defTestFn' (D_inf : QuatAlg F) (v₀ : New.FinPlace F)
    (φ_v₀ : D_inf.atFinPlace v₀ ≃ₐ[New.LocField v₀] Matrix (Fin 2) (Fin 2) (New.LocField v₀))
    (m : ℕ) (K' K₀ : Subgroup D_inf.QuatAdelic)
    (hK₀_le : K₀ ≤ K') (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map φ_v₀.toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ φ_v₀)
    {φ_away : quatAwaySubgroup D_inf v₀ → ℂ} {f_v₀ : GL (Fin 2) (New.LocField v₀) → ℂ}
    (hφ : IsGrpTestFn (K_away_inf D_inf v₀ K₀) φ_away)
    (hf : IsGrpTestFn (New.localCongruence (Fin 2) v₀ m) f_v₀) :
    IsQuatTestFn D_inf K₀ (defTestFn D_inf v₀ φ_v₀ φ_away f_v₀) := by
  have hK₀ : K₀ = ((K_away_inf D_inf v₀ K₀).prod (New.localCongruence (Fin 2) v₀ m)).comap
      (defProdEquiv' D_inf v₀ φ_v₀).toMonoidHom :=
    Subgroup.ext fun u ↦ (mem_K₀_iff_product D_inf v₀ φ_v₀ m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀ u).trans Iff.rfl
  change IsGrpTestFn K₀ (grpProdFn (defProdEquiv' D_inf v₀ φ_v₀) φ_away f_v₀)
  rw [hK₀]
  exact isGrpTestFn_grpProdFn (defProdEquiv' D_inf v₀ φ_v₀)
    (K_away_inf D_inf v₀ K₀) (New.localCongruence (Fin 2) v₀ m) hφ hf

lemma isQuatTestFn_indefTestFn' {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀) (𝒪₀ : D_v₀.QuatOrder) (m : ℕ)
    {φ_away : quatAwaySubgroup D_inf v₀ → ℂ} {f_v₀ : (D_v₀.atFinPlace v₀)ˣ → ℂ}
    (hφ : IsGrpTestFn (K_away_inf D_inf v₀ K₀) φ_away)
    (hf : IsGrpTestFn (divCongruence D_v₀ 𝒪₀ v₀ m) f_v₀) :
    IsQuatTestFn D_v₀ (indefLevelSubgroup iso 𝒪₀ m) (indefTestFn iso φ_away f_v₀) := by
  let e : D_v₀.QuatAdelic ≃* quatAwaySubgroup D_inf v₀ × (D_v₀.atFinPlace v₀)ˣ :=
    (quatProductEquiv D_v₀ v₀).trans (MulEquiv.prodCongr iso.toMulEquiv.symm (MulEquiv.refl _))
  have hK : indefLevelSubgroup iso 𝒪₀ m =
      ((K_away_inf D_inf v₀ K₀).prod (divCongruence D_v₀ 𝒪₀ v₀ m)).comap e.toMonoidHom :=
    Subgroup.ext fun g ↦ and_congr
      ⟨fun ⟨y, hy, hyx⟩ ↦ by
          change iso.toMulEquiv y = (quatProductEquiv D_v₀ v₀ g).1 at hyx
          change iso.toMulEquiv.symm (quatProductEquiv D_v₀ v₀ g).1 ∈ _
          rw [← hyx, iso.toMulEquiv.symm_apply_apply]; exact hy,
       fun hx ↦ ⟨iso.toMulEquiv.symm (quatProductEquiv D_v₀ v₀ g).1, hx,
          iso.toMulEquiv.apply_symm_apply _⟩⟩ Iff.rfl
  change IsGrpTestFn (indefLevelSubgroup iso 𝒪₀ m) (grpProdFn e φ_away f_v₀)
  rw [hK]
  exact isGrpTestFn_grpProdFn e (K_away_inf D_inf v₀ K₀) (divCongruence D_v₀ 𝒪₀ v₀ m) hφ hf

lemma grpConv_awayHeckeS_comm (D : QuatAlg F) (v₀ : New.FinPlace F)
    (φ : ∀ v : New.FinPlace F, D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K₀ : Subgroup D.QuatAdelic) (w : New.FinPlace F) (hw : w ≠ v₀)
    {ψ : quatAwaySubgroup D v₀ → ℂ} (hψ : IsGrpTestFn (K_away_inf D v₀ K₀) ψ) :
    grpConv (K_away_inf D v₀ K₀) (awayHeckeS D v₀ φ K₀ w hw) ψ =
      grpConv (K_away_inf D v₀ K₀) ψ (awayHeckeS D v₀ φ K₀ w hw) := by
  let K := K_away_inf D v₀ K₀
  let s := awayDiagS D v₀ φ w hw
  have hs_comm (x : quatAwaySubgroup D v₀) : s⁻¹ * x = x * s⁻¹ := by
    have := awayDiagS_comm D v₀ φ w hw x
    calc s⁻¹ * x = s⁻¹ * (x * s) * s⁻¹ := by group
      _ = s⁻¹ * (s * x) * s⁻¹ := by rw [this]
      _ = x * s⁻¹ := by group
  ext x; simp only [grpConv]
  have hL : (∑' r : quatAwaySubgroup D v₀ ⧸ K, awayHeckeS D v₀ φ K₀ w hw r.out * ψ (r.out⁻¹ * x)) =
      ψ (s⁻¹ * x) := by
    rw [tsum_eq_single (QuotientGroup.mk s) fun r hr ↦ by
      have hn : s⁻¹ * r.out ∉ K := fun h ↦ hr <|
        (QuotientGroup.out_eq' r).symm.trans (QuotientGroup.eq.mpr h).symm
      change (if s⁻¹ * r.out ∈ K then (1 : ℂ) else 0) * ψ (r.out⁻¹ * x) = 0
      simp [hn]]
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K s
    have hu' : (QuotientGroup.mk (s := K) s).out = s * u := hu
    rw [hu']
    have hsu : s⁻¹ * (s * u) = u := by group
    change (if s⁻¹ * (s * u) ∈ K then (1 : ℂ) else 0) * ψ ((s * u)⁻¹ * x) = ψ (s⁻¹ * x)
    rw [hsu]; simp [u.2, _root_.mul_inv_rev, mul_assoc]
    exact hψ.1 u⁻¹ (K.inv_mem u.2) (s⁻¹ * x)
  have hR : (∑' r : quatAwaySubgroup D v₀ ⧸ K, ψ r.out * awayHeckeS D v₀ φ K₀ w hw (r.out⁻¹ * x)) =
      ψ (s⁻¹ * x) := by
    rw [tsum_eq_single (QuotientGroup.mk (s⁻¹ * x)) fun r hr ↦ by
      have hn : s⁻¹ * (r.out⁻¹ * x) ∉ K := fun h ↦ hr <| by
        have h' : r.out⁻¹ * (s⁻¹ * x) ∈ K := by
          rwa [hs_comm, mul_assoc, ← hs_comm x] at h
        exact (QuotientGroup.out_eq' r).symm.trans (QuotientGroup.eq.mpr h')
      change ψ r.out * (if s⁻¹ * (r.out⁻¹ * x) ∈ K then (1 : ℂ) else 0) = 0
      simp [hn]]
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K (s⁻¹ * x)
    have hu' : (QuotientGroup.mk (s := K) (s⁻¹ * x)).out = (s⁻¹ * x) * u := hu
    rw [hu']
    have hin : s⁻¹ * (((s⁻¹ * x) * u)⁻¹ * x) ∈ K := by
      have heq : s⁻¹ * (((s⁻¹ * x) * u)⁻¹ * x) = u⁻¹ := by
        rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
        calc s⁻¹ * (u.1⁻¹ * (x⁻¹ * s) * x)
            = s⁻¹ * u.1⁻¹ * (x⁻¹ * s * x) := by group
          _ = u.1⁻¹ * s⁻¹ * (x⁻¹ * s * x) := by rw [← hs_comm u.1⁻¹]
          _ = u.1⁻¹ * (s⁻¹ * (x⁻¹ * (s * x))) := by group
          _ = u.1⁻¹ := by
            rw [show s⁻¹ * (x⁻¹ * (s * x)) = 1 by
              rw [awayDiagS_comm D v₀ φ w hw x]; dsimp [s]; group, mul_one]
      rw [heq]; exact K.inv_mem u.2
    change ψ (s⁻¹ * x * u) * (if s⁻¹ * (((s⁻¹ * x) * u)⁻¹ * x) ∈ K then (1 : ℂ) else 0) = ψ (s⁻¹ * x)
    simp only [hin, ↓reduceIte, mul_one]; exact hψ.2.1 u.1 u.2 (s⁻¹ * x)
  exact hL.trans hR.symm

lemma awayDiagS_eigenvalue_ne_zero (D : QuatAlg F) (w' : QuatWeight F) (s : D.QuatAdelic)
    (g : DefiniteQuatFn D w') (hg0 : g ≠ 0) (c : ℂ) (hc : quatRightTranslate s g = c • g) :
    c ≠ 0 := by
  intro h0
  rw [h0, zero_smul] at hc
  apply hg0; ext x idx
  have h1 := congrFun (congrFun (congrArg (quatRightTranslate s⁻¹) hc) x) idx
  simpa [quatRightTranslate, mul_assoc] using h1

lemma trace_proj_centerKill_ne_zero {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (P_W T_q S_q B_away : End ℂ W) (hP_idemp : P_W * P_W = P_W)
    (hPT : Commute P_W T_q) (hPS : Commute P_W S_q) (hPB : Commute P_W B_away)
    (g : W) (hg0 : g ≠ 0) (hgP : P_W g = g)
    (c_T c_S d_q : ℂ) (hd_q : d_q ≠ 0) (hc_S : c_S ≠ 0)
    (hWT : ∀ x : W, x ∈ End.maxGenEigenspace T_q c_T)
    (hWS : ∀ x : W, x ∈ End.maxGenEigenspace S_q c_S)
    (hB_def : (c_T ≠ 0 → B_away = T_q) ∧ (c_T = 0 → B_away = T_q ^ 2 - d_q • S_q)) :
    LinearMap.trace ℂ W (B_away * P_W) ≠ 0 := by
  let U : Submodule ℂ W := LinearMap.range P_W
  have hgU : g ∈ U := ⟨g, hgP⟩
  have hU_ne : U ≠ ⊥ := fun hbot ↦ hg0 (by simpa [hbot] using hgU)
  have hU_pos : 0 < Module.finrank ℂ U :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hU_ne)
  have hBU_mem : ∀ x : W, (B_away * P_W) x ∈ U := fun x ↦ by
    rw [← hPB.eq]; exact ⟨B_away x, rfl⟩
  have h_tr_U : LinearMap.trace ℂ W (B_away * P_W) =
      LinearMap.trace ℂ U ((B_away * P_W).restrict fun x _ ↦ hBU_mem x) :=
    (LinearMap.trace_comp_comm' U.subtype ((B_away * P_W).codRestrict U hBU_mem)).symm
  have hTU_mem : ∀ x ∈ U, T_q x ∈ U := by
    rintro _ ⟨y, rfl⟩; change T_q (P_W y) ∈ _; rw [← mul_apply_eq_comp, ← hPT.eq]; exact ⟨T_q y, rfl⟩
  have hSU_mem : ∀ x ∈ U, S_q x ∈ U := by
    rintro _ ⟨y, rfl⟩; change S_q (P_W y) ∈ _; rw [← mul_apply_eq_comp, ← hPS.eq]; exact ⟨S_q y, rfl⟩
  have hres_trace {f : End ℂ W} (hf_mem : ∀ x ∈ U, f x ∈ U) (c : ℂ)
      (heig : ∀ x : W, x ∈ End.maxGenEigenspace f c) :
      LinearMap.trace ℂ U (f.restrict hf_mem) = c * (Module.finrank ℂ U : ℂ) := by
    let b := Module.finBasis ℂ U
    choose N hN using fun i ↦ (End.mem_maxGenEigenspace f c (b i).1).1 (heig (b i).1)
    have hpow_res (k : ℕ) (x : U) : (((f.restrict hf_mem - c • (1 : End ℂ U)) ^ k) x).1 =
        ((f - c • (1 : End ℂ W)) ^ k) x.1 := by
      induction k generalizing x with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_apply_eq_comp, ih]
        simp [pow_succ, mul_apply_eq_comp]
    have hnil : IsNilpotent (f.restrict hf_mem - c • (1 : End ℂ U)) := ⟨Finset.univ.sup N,
      b.ext fun i ↦ Subtype.ext <| by
        rw [← Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i)), pow_add, mul_apply_eq_comp,
          hpow_res, hpow_res, hN i, map_zero, LinearMap.zero_apply, Submodule.coe_zero]⟩
    exact sub_eq_zero.1 (by simpa using isNilpotent_trace_of_isNilpotent hnil)
  have h_res_eq : (B_away * P_W).restrict (fun x _ ↦ hBU_mem x) =
      if h : c_T ≠ 0 then T_q.restrict hTU_mem
      else (T_q.restrict hTU_mem) ^ 2 - d_q • (S_q.restrict hSU_mem) := by
    ext ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := hx
    have hPy : P_W (P_W y) = P_W y := by rw [← mul_apply_eq_comp, hP_idemp]
    split_ifs with hc
    · simp only [LinearMap.restrict_apply, mul_apply_eq_comp, hPy, hB_def.1 hc]
    · simp only [LinearMap.restrict_apply, mul_apply_eq_comp, hPy,
        hB_def.2 (not_not.mp hc), LinearMap.sub_apply, LinearMap.smul_apply, sq,
        Submodule.coe_sub, Submodule.coe_smul_of_tower]
  rw [h_tr_U, h_res_eq]
  split_ifs with hc
  · rw [hres_trace hTU_mem c_T hWT]
    exact mul_ne_zero hc (Nat.cast_ne_zero.mpr hU_pos.ne')
  · simp only [map_sub, map_smul, smul_eq_mul]
    have hT0 : LinearMap.trace ℂ U ((T_q.restrict hTU_mem) ^ 2) = 0 := by
      let b := Module.finBasis ℂ U
      have hc0 : c_T = 0 := not_not.mp hc
      choose N hN using fun i ↦ (End.mem_maxGenEigenspace T_q 0 (b i).1).1 (hc0 ▸ hWT (b i).1)
      have hT_pow (k : ℕ) (x : U) : (((T_q.restrict hTU_mem) ^ k) x).1 = (T_q ^ k) x.1 := by
        induction k generalizing x with
        | zero => simp
        | succ k ih => rw [pow_succ, mul_apply_eq_comp, ih, LinearMap.restrict_apply,
            ← mul_apply_eq_comp, ← pow_succ]
      let M := Finset.univ.sup N
      have hnilT : IsNilpotent ((T_q.restrict hTU_mem) ^ 2) := ⟨M,
        b.ext fun i ↦ Subtype.ext <| by
          have hle : N i ≤ M := Finset.le_sup (Finset.mem_univ i)
          have h2M : 2 * M = (M - N i + M) + N i := by omega
          rw [← pow_mul, h2M, pow_add, mul_apply_eq_comp, hT_pow, hT_pow,
            (by simpa using hN i : (T_q ^ N i) (b i).1 = 0), map_zero,
            LinearMap.zero_apply, Submodule.coe_zero]⟩
      exact isNilpotent_iff_eq_zero.mp (isNilpotent_trace_of_isNilpotent hnilT)
    rw [hT0, hres_trace hSU_mem c_S hWS, zero_sub, neg_ne_zero]
    exact mul_ne_zero hd_q (mul_ne_zero hc_S (Nat.cast_ne_zero.mpr hU_pos.ne'))

lemma exists_joint_eigenvector_of_inf_maxGen_ne_bot {ι : Type*} {U : Type*}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {F : ι → End ℂ U} (hF : ∀ i j : ι, Commute (F i) (F j)) (θ : ι → ℂ)
    (hne : (⨅ i : ι, End.maxGenEigenspace (F i) (θ i)) ≠ ⊥) :
    ∃ x : U, x ≠ 0 ∧ ∀ i : ι, F i x = θ i • x := by
  let S := ⨅ i : ι, End.maxGenEigenspace (F i) (θ i)
  have _ : Nontrivial S := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨χ, -, x, hxS, hx_ne, hχ⟩ := New.exists_eigenvector_of_commute F
    (fun i x hx ↦ New.apply_mem_iInf_maxGenEigenspace_of_commute (hF i) θ x hx)
    (fun i j x _ ↦ LinearMap.congr_fun (hF i j).eq x) (U := ⊥) bot_ne_top
  refine ⟨x, hx_ne, fun i ↦ ?_⟩
  have h1 : x ∈ End.maxGenEigenspace (F i) (θ i) := (Submodule.mem_iInf _).1 hxS i
  have hμ : χ i = θ i := by_contra fun hne' ↦ hx_ne (Submodule.disjoint_def.1
    (End.disjoint_genEigenspace (F i) hne' ⊤ ⊤) x
    (End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (hχ i))) h1)
  simpa [hμ] using hχ i

end Lib.HilbertGalois.SJL
