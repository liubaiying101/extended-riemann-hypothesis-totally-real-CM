module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupport
public import Lib.HilbertGalois.BaseChange.QuatOrbitalVolume
public import Lib.HilbertGalois.BaseChange.QuatTraceSetupDef
import Lib.HilbertGalois.BaseChange.LocalUnramTestFn
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTriv
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTrivAux
import Lib.HilbertGalois.BaseChange.QuatOrbitalFactorizationF
import Lib.HilbertGalois.BaseChange.QuatOrbitalFactorizationLAux
import Lib.HilbertGalois.BaseChange.QuatOrbitalFactorizationLFiber
import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalProd
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux1
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-! # Global-to-local twisted orbital factorization on `L` -/

@[expose] public section
noncomputable section
open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois
namespace Lib.HilbertGalois.BaseChange
section OrbitalFactorizationL
variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]
  {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
  {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v} {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ}

private lemma split_doubleCoset_out {G R : Type*} [Group G] {m : ℕ} (hm : 0 < m) (F : (Fin m → G) → R) (H K : Subgroup (Fin m → G)) (δ x : Fin m → G)
    (hH : ∀ h ∈ H, h⁻¹ * δ * splitShift hm h = δ) (hK : ∀ y, ∀ k ∈ K, F (k⁻¹ * y * splitShift hm k) = F y) :
    F ((DoubleCoset.mk H K x).out⁻¹ * δ * splitShift hm (DoubleCoset.mk H K x).out) = F (x⁻¹ * δ * splitShift hm x) :=
  factLFib_fun_doubleCoset_out (⟨⟨splitShift hm, rfl⟩, fun _ _ ↦ rfl⟩ : (Fin m → G) →* (Fin m → G)) F H K δ x hH hK
private lemma c_mk_fib_wd (C : LOrbData Q p σ w_v hw_v x) (g₁ g₂ : (baseChangeQuat Q.D L).QuatAdelic)
    (heq : DoubleCoset.mk (LOrb_A_L C) (LOrb_ZK C) g₁ = DoubleCoset.mk (LOrb_A_L C) (LOrb_ZK C) g₂) : LOrbFib.mkOf C g₁ = LOrbFib.mkOf C g₂ := by
  have hiso := letI := C.hgal; centralizer_adelic_comm_and_baseChange_iso Q.D Q.D_def C.hp C.hdeg σ C.hσ_ord C.γ C.hreg C.δ C.hnorm
  have hplc := letI := C.hgal; factLAux_placewise_centralizer_and_ref C.hp C.hdeg C.hσ_ord C.γ C.hreg C.δ C.hnorm
  obtain ⟨a, ha, k, hk, rfl⟩ := (DoubleCoset.eq (H := LOrb_A_L C) (K := LOrb_ZK C)).mp heq.symm
  dsimp only [LOrb_A_L] at ha; rw [← hiso.2.2.1] at ha; obtain ⟨a_F, ha_F, rfl⟩ := ha
  have hk_loc := (factLFib_zk_L_mem_iff C.S k).mp hk; have ha_cent (u) : LOrb_pF Q u a_F ∈ locCentralizer (LOrb_γ_u C u) := by
    change (LOrb_pF Q u a_F)⁻¹ * LOrb_γ_u C u * LOrb_pF Q u a_F = LOrb_γ_u C u; have h1 := congrArg (LOrb_pF Q u) ha_F; dsimp only [LOrb_pF, LOrb_γ_u] at h1 ⊢; simpa [MonoidHom.id_apply, map_mul, map_inv] using h1
  ext1 u; by_cases h : LOrb_IsSplit (L := L) u
  · refine LOrbFib.ext_sp h ((DoubleCoset.eq (H := LOrb_H_sp C u h) (K := LOrb_ZK_sp C u)).mpr ?_)
    obtain ⟨_, _, hsp_c, _⟩ := hplc.2.2 u (C.w₀ u h) (C.hw_i u h) (C.e u h) (C.he u h)
    have ha_sp : (fun _ : Fin p ↦ LOrb_pF Q u a_F) ∈ LOrb_H_sp C u h := by
      rw [show LOrb_H_sp C u h = splitTwistedCentralizer C.hp.pos (LOrb_δ_u_of C u h) from rfl, hsp_c]
      exact ⟨LOrb_pF Q u a_F, ha_cent u, funext fun i ↦ by rw [← factLFib_hmL_locMap C u h i (LOrb_pF Q u a_F), ← hplc.1 u (LOrb_w_of C u h i) (C.hw_i u h i) a_F]; rfl⟩
    refine ⟨_, inv_mem ha_sp, (LOrb_g_sp C u h k)⁻¹, inv_mem (by dsimp only [LOrb_ZK_sp]; rw [factLFib_zk_pi_sup_eq]; exact fun i _ ↦ (factLFib_hmL_ZK_iff C u h i _).mpr (hk_loc _)), funext fun i ↦ ?_⟩
    have hbc := hplc.1 u (LOrb_w_of C u h i) (C.hw_i u h i) a_F; change LOrb_g_sp C u h g₂ i = (LOrb_pF Q u a_F)⁻¹ * LOrb_g_sp C u h (LOrb_bc Q L a_F * g₂ * k) i * (LOrb_g_sp C u h k i)⁻¹
    dsimp only [LOrb_g_sp, LOrb_pL, LOrb_pF, LOrb_bc] at hbc ⊢; simp only [map_mul, hbc, factLFib_hmL_locMap C u h i]; group
  · refine LOrbFib.ext_ns h ((DoubleCoset.eq (H := LOrb_H_ns C u h) (K := LOrb_ZK_ns C u h)).mpr ?_)
    obtain ⟨_, _, hns_c, _⟩ := hplc.2.1 u (LOrb_w_ns C u h) (LOrb_hw_ns C u h) (LOrb_hw_fix_ns C u h)
    have ha_ns : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) (LOrb_hw_ns C u h)) (LOrb_pF Q u a_F) ∈ LOrb_H_ns C u h := by
      rw [show LOrb_H_ns C u h = locTwistedCentralizer (LOrb_σ_loc_ns C u h) (LOrb_δ_w C (LOrb_w_ns C u h)) from rfl, hns_c]; exact ⟨LOrb_pF Q u a_F, ha_cent u, rfl⟩
    refine ⟨_, (LOrb_H_ns C u h).inv_mem ha_ns, (LOrb_pL Q (LOrb_w_ns C u h) k)⁻¹, inv_mem (hk_loc _), ?_⟩
    have hbc := hplc.1 u (LOrb_w_ns C u h) (LOrb_hw_ns C u h) a_F; dsimp only [LOrb_pL, LOrb_pF, LOrb_bc] at hbc ⊢; simp only [map_mul, hbc]; group
private lemma c_mk_fib_fin (C : LOrbData Q p σ w_v hw_v x) (g : (baseChangeQuat Q.D L).QuatAdelic) :
    {u : New.FinPlace F | LOrbFib.mkOf C g u ≠ LOrbFib.base C u}.Finite := by
  refine (((restricted_prod_K_L C.S).1 g).image (fun w ↦ w.below F)).subset fun u hu ↦ by_contra fun hnu ↦ hu ?_
  have hK : ∀ w : New.FinPlace L, w.below F = u → LOrb_pL Q w g ∈ C.S.K_L_loc w := fun w hw ↦ not_not.mp fun hnot ↦ hnu ⟨w, hnot, hw⟩
  by_cases h : LOrb_IsSplit (L := L) u
  · refine LOrbFib.ext_sp h ((DoubleCoset.eq (H := LOrb_H_sp C u h) (K := LOrb_ZK_sp C u)).mpr ⟨1, one_mem _, (LOrb_g_sp C u h g)⁻¹, ?_, by rw [one_mul, mul_inv_cancel]⟩)
    dsimp only [LOrb_ZK_sp]; rw [factLFib_zk_pi_sup_eq]; exact fun i _ ↦ inv_mem (Subgroup.mem_sup_right ((factLFib_hmL_K_iff C u h i _).mpr (hK _ (C.hw_i u h i))))
  · exact LOrbFib.ext_ns h ((DoubleCoset.eq (H := LOrb_H_ns C u h) (K := LOrb_ZK_ns C u h)).mpr ⟨1, one_mem _, (LOrb_pL Q (LOrb_w_ns C u h) g)⁻¹, inv_mem (Subgroup.mem_sup_right (hK _ (LOrb_hw_ns C u h))), by rw [one_mul, mul_inv_cancel]⟩)
private lemma c_mk_fib_inj (C : LOrbData Q p σ w_v hw_v x) (g₁ g₂ : (baseChangeQuat Q.D L).QuatAdelic)
    (heq : LOrbFib.mkOf C g₁ = LOrbFib.mkOf C g₂) : DoubleCoset.mk (LOrb_A_L C) (LOrb_ZK C) g₁ = DoubleCoset.mk (LOrb_A_L C) (LOrb_ZK C) g₂ := by
  classical
  have hiso := letI := C.hgal; centralizer_adelic_comm_and_baseChange_iso Q.D Q.D_def C.hp C.hdeg σ C.hσ_ord C.γ C.hreg C.δ C.hnorm
  have hplc := letI := C.hgal; factLAux_placewise_centralizer_and_ref C.hp C.hdeg C.hσ_ord C.γ C.hreg C.δ C.hnorm
  let U_bad := (((restricted_prod_K_L C.S).1 g₁).toFinset ∪ ((restricted_prod_K_L C.S).1 g₂).toFinset).image (fun w ↦ w.below F)
  have hloc (u : New.FinPlace F) : ∃ a_u ∈ locCentralizer (LOrb_γ_u C u), (u ∉ U_bad → a_u = 1) ∧
      ∀ w : New.FinPlace L, w.below F = u → ∀ a_F : Q.D.QuatAdelic, LOrb_pF Q u a_F = a_u → (LOrb_pL Q w (LOrb_bc Q L a_F) * LOrb_pL Q w g₁)⁻¹ * LOrb_pL Q w g₂ ∈ locCenter w ⊔ C.S.K_L_loc w := by
    by_cases hu : u ∈ U_bad
    · by_cases h : LOrb_IsSplit (L := L) u
      · have hmk_eq : DoubleCoset.mk (LOrb_H_sp C u h) (LOrb_ZK_sp C u) (LOrb_g_sp C u h g₁) = DoubleCoset.mk (LOrb_H_sp C u h) (LOrb_ZK_sp C u) (LOrb_g_sp C u h g₂) := congrArg (fun f ↦ f.sp h) (congrFun heq u)
        obtain ⟨h_u, hh_u, k_u, hk_u, hk_eq⟩ := (DoubleCoset.eq (H := LOrb_H_sp C u h) (K := LOrb_ZK_sp C u)).mp hmk_eq
        obtain ⟨_, _, hsp_c, _⟩ := hplc.2.2 u (C.w₀ u h) (C.hw_i u h) (C.e u h) (C.he u h)
        rw [show LOrb_H_sp C u h = splitTwistedCentralizer C.hp.pos (LOrb_δ_u_of C u h) from rfl, hsp_c] at hh_u; obtain ⟨a_u, ha_u, rfl⟩ := hh_u
        refine ⟨a_u, ha_u, fun hnu ↦ absurd hu hnu, fun w hw a_F ha_F ↦ ?_⟩
        obtain ⟨i, hi⟩ := (letI := C.hgal; split_place_structure C.S C.hp C.hdeg C.hσ_ord h (C.hw_i u h ⟨0, C.hp.pos⟩)).2.2.1 w hw
        rw [Function.iterate_zero_apply] at hi; have hi' : w = LOrb_w_of C u h i := hi.symm; subst hi'
        have hbc := hplc.1 u (LOrb_w_of C u h i) (C.hw_i u h i) a_F; dsimp only [LOrb_pL, LOrb_pF, LOrb_bc] at hbc ha_F ⊢; rw [hbc, ha_F, mul_inv_rev, ← factLFib_hmL_ZK_iff C u h i]
        have hmL_eq : LOrb_mL_of C u h i ((LOrb_pL Q (LOrb_w_of C u h i) g₁)⁻¹ * (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) (C.hw_i u h i)) a_u)⁻¹ * LOrb_pL Q (LOrb_w_of C u h i) g₂) = k_u i := by
          simp only [map_mul, map_inv, factLFib_hmL_locMap]; change (LOrb_g_sp C u h g₁ i)⁻¹ * a_u⁻¹ * LOrb_g_sp C u h g₂ i = k_u i; rw [hk_eq]; simp only [Pi.mul_apply, MonoidHom.pi_apply, MonoidHom.id_apply]; group
        rw [hmL_eq]; dsimp only [LOrb_ZK_sp] at hk_u; exact (factLFib_zk_pi_sup_eq (C.S.K'_F_loc u) ▸ hk_u) i (Set.mem_univ i)
      · have hmk_eq : DoubleCoset.mk (LOrb_H_ns C u h) (LOrb_ZK_ns C u h) (LOrb_pL Q (LOrb_w_ns C u h) g₁) = DoubleCoset.mk (LOrb_H_ns C u h) (LOrb_ZK_ns C u h) (LOrb_pL Q (LOrb_w_ns C u h) g₂) := congrArg (fun f ↦ f.ns h) (congrFun heq u)
        obtain ⟨h_w, hh_w, k_w, hk_w, hk_eq⟩ := (DoubleCoset.eq (H := LOrb_H_ns C u h) (K := LOrb_ZK_ns C u h)).mp hmk_eq
        obtain ⟨_, _, hns_c, _⟩ := hplc.2.1 u (LOrb_w_ns C u h) (LOrb_hw_ns C u h) (LOrb_hw_fix_ns C u h)
        rw [show LOrb_H_ns C u h = locTwistedCentralizer (LOrb_σ_loc_ns C u h) (LOrb_δ_w C (LOrb_w_ns C u h)) from rfl, hns_c] at hh_w; obtain ⟨a_u, ha_u, rfl⟩ := hh_w
        refine ⟨a_u, ha_u, fun hnu ↦ absurd hu hnu, fun w hw a_F ha_F ↦ ?_⟩
        have hweq := LOrb_huniq_ns C u h w hw; subst hweq; have hbc := hplc.1 u (LOrb_w_ns C u h) (LOrb_hw_ns C u h) a_F
        rw [show LOrb_pL Q (LOrb_w_ns C u h) (LOrb_bc Q L a_F) = Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) (LOrb_hw_ns C u h)) (LOrb_pF Q u a_F) from hbc, ha_F, hk_eq,
          show (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) (LOrb_hw_ns C u h)) a_u * LOrb_pL Q (LOrb_w_ns C u h) g₁)⁻¹ * (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) (LOrb_hw_ns C u h)) a_u * LOrb_pL Q (LOrb_w_ns C u h) g₁ * k_w) = k_w by group]; exact hk_w
    · refine ⟨1, one_mem _, fun _ ↦ rfl, fun w hw a_F ha_F ↦ ?_⟩
      have h1 : LOrb_pL Q w g₁ ∈ C.S.K_L_loc w := not_not.mp fun hn ↦ hu (Finset.mem_image.mpr ⟨w, Finset.mem_union_left _ (((restricted_prod_K_L C.S).1 g₁).mem_toFinset.mpr hn), hw⟩)
      have h2 : LOrb_pL Q w g₂ ∈ C.S.K_L_loc w := not_not.mp fun hn ↦ hu (Finset.mem_image.mpr ⟨w, Finset.mem_union_right _ (((restricted_prod_K_L C.S).1 g₂).mem_toFinset.mpr hn), hw⟩)
      rw [show LOrb_pL Q w (LOrb_bc Q L a_F) = Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) (LOrb_pF Q u a_F) from hplc.1 u w hw a_F, ha_F, map_one, one_mul]; exact Subgroup.mem_sup_right (mul_mem (inv_mem h1) h2)
  choose a_loc ha_cent ha_triv hk_w using hloc
  obtain ⟨a_F, ha_F⟩ := (restricted_prod_K'_F C.S).2 a_loc (U_bad.finite_toSet.subset fun u hu ↦ by_contra fun hnu ↦ hu (by rw [ha_triv u hnu]; exact one_mem _))
  have ha_AF : a_F ∈ LOrb_A_F C := factLFib_evalAt_joint_inj Q.D fun u ↦ Units.map_injective (Q.φ u).injective <| by
    change Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (a_F⁻¹ * Q.D.diagEmb C.γ * a_F)) = Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u (Q.D.diagEmb C.γ))
    simp only [map_mul, map_inv]; change (LOrb_pF Q u a_F)⁻¹ * LOrb_γ_u C u * LOrb_pF Q u a_F = LOrb_γ_u C u; dsimp only [LOrb_pF] at ha_F ⊢; rw [ha_F u]; exact ha_cent u
  exact (DoubleCoset.eq (H := LOrb_A_L C) (K := LOrb_ZK C)).mpr ⟨LOrb_bc Q L a_F,
    show LOrb_bc Q L a_F ∈ LOrb_A_L C from by dsimp only [LOrb_A_L, LOrb_bc]; rw [← hiso.2.2.1]; exact Subgroup.mem_map_of_mem (LOrb_bc Q L) ha_AF,
    (LOrb_bc Q L a_F * g₁)⁻¹ * g₂, (factLFib_zk_L_mem_iff C.S _).mpr fun w ↦ by simpa [LOrb_pL, LOrb_bc, map_mul, map_inv] using hk_w (w.below F) w rfl a_F (ha_F _), by group⟩
private lemma c_mk_fib_surj (C : LOrbData Q p σ w_v hw_v x) :
    Function.Surjective (fun g : (baseChangeQuat Q.D L).QuatAdelic ↦ (⟨LOrbFib.mkOf C g, c_mk_fib_fin C g⟩ : {y : ∀ u, LOrbFib C u // {u | y u ≠ LOrbFib.base C u}.Finite})) := by
  classical
  rintro ⟨y, hy⟩
  have hfib_fin (u : New.FinPlace F) : {w : New.FinPlace L | w.below F = u}.Finite := by
    by_cases h : LOrb_IsSplit (L := L) u
    · exact (Set.finite_range (LOrb_w_of C u h)).subset fun w hw ↦ let ⟨i, hi⟩ := (letI := C.hgal; split_place_structure C.S C.hp C.hdeg C.hσ_ord h (C.hw_i u h ⟨0, C.hp.pos⟩)).2.2.1 w hw; ⟨i, by simpa [LOrb_w_of] using hi⟩
    · exact (Set.finite_singleton (LOrb_w_ns C u h)).subset fun w hw ↦ LOrb_huniq_ns C u h w hw
  let g_fib (u : New.FinPlace F) (w : New.FinPlace L) (hw : w.below F = u) : GL (Fin 2) (New.LocField w) :=
    if hu : u ∈ hy.toFinset then if h : LOrb_IsSplit (L := L) u then Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) (((y u).sp h).out ((letI := C.hgal; split_place_structure C.S C.hp C.hdeg C.hσ_ord h (C.hw_i u h ⟨0, C.hp.pos⟩)).2.2.1 w hw).choose) else (LOrb_huniq_ns C u h w hw) ▸ ((y u).ns h).out else 1
  obtain ⟨g, hg⟩ := (restricted_prod_K_L C.S).2 (fun w ↦ g_fib (w.below F) w rfl) ((hy.toFinset.finite_toSet.biUnion fun u _ ↦ hfib_fin u).subset fun w hw ↦ by_contra fun hn ↦ hw (by
    have hnu : w.below F ∉ hy.toFinset := fun hm ↦ hn (Set.mem_biUnion hm rfl); change g_fib (w.below F) w rfl ∈ C.S.K_L_loc w; dsimp only [g_fib]; rw [dite_eq_right hnu]; exact one_mem _))
  have hg_fib (u w) (hw : w.below F = u) : LOrb_pL Q w g = g_fib u w hw := (hg w).trans (by subst hw; rfl)
  refine ⟨g, Subtype.ext (funext fun u ↦ ?_)⟩; by_cases hu_ne : u ∈ hy.toFinset
  · by_cases h : LOrb_IsSplit (L := L) u
    · refine LOrbFib.ext_sp h ?_; change DoubleCoset.mk (LOrb_H_sp C u h) (LOrb_ZK_sp C u) (LOrb_g_sp C u h g) = (y u).sp h; rw [← DoubleCoset.out_eq' ((y u).sp h)]; congr 1; ext1 i
      change LOrb_mL_of C u h i (LOrb_pL Q (LOrb_w_of C u h i) g) = _; rw [hg_fib u (LOrb_w_of C u h i) (C.hw_i u h i)]; dsimp only [g_fib]; rw [dite_eq_left hu_ne, dite_eq_left h]
      have hstr := letI := C.hgal; split_place_structure C.S C.hp C.hdeg C.hσ_ord h (C.hw_i u h ⟨0, C.hp.pos⟩); rw [hstr.2.1 (hstr.2.2.1 (LOrb_w_of C u h i) (C.hw_i u h i)).choose_spec, factLFib_hmL_locMap C u h i]
    · refine LOrbFib.ext_ns h ?_; change DoubleCoset.mk (LOrb_H_ns C u h) (LOrb_ZK_ns C u h) (LOrb_pL Q (LOrb_w_ns C u h) g) = (y u).ns h
      rw [← DoubleCoset.out_eq' ((y u).ns h)]; congr 1; rw [hg_fib u (LOrb_w_ns C u h) (LOrb_hw_ns C u h)]; dsimp only [g_fib]; rw [dite_eq_left hu_ne, dite_eq_right h]
  · dsimp only; rw [not_not.mp fun hne ↦ hu_ne (hy.mem_toFinset.mpr hne)]; by_cases h : LOrb_IsSplit (L := L) u
    · refine LOrbFib.ext_sp h ((DoubleCoset.eq (H := LOrb_H_sp C u h) (K := LOrb_ZK_sp C u)).mpr ⟨1, one_mem _, 1, one_mem _, ?_⟩)
      rw [one_mul, mul_one]; refine funext fun i ↦ ?_; change (1 : GL (Fin 2) (New.LocField u)) = LOrb_mL_of C u h i (LOrb_pL Q (LOrb_w_of C u h i) g); rw [hg_fib u (LOrb_w_of C u h i) (C.hw_i u h i)]; dsimp only [g_fib]; rw [dite_eq_right hu_ne, map_one]
    · refine LOrbFib.ext_ns h ((DoubleCoset.eq (H := LOrb_H_ns C u h) (K := LOrb_ZK_ns C u h)).mpr ⟨1, one_mem _, 1, one_mem _, ?_⟩)
      rw [hg_fib u (LOrb_w_ns C u h) (LOrb_hw_ns C u h), one_mul, mul_one]; dsimp only [g_fib]; rw [dite_eq_right hu_ne]
private def c_e_dc (C : LOrbData Q p σ w_v hw_v x) :
    DoubleCoset.Quotient (LOrb_A_L C : Set (baseChangeQuat Q.D L).QuatAdelic) (LOrb_ZK C : Set _) ≃ {y : ∀ u, LOrbFib C u // {u | y u ≠ LOrbFib.base C u}.Finite} :=
  Equiv.ofBijective (Quotient.lift (fun g ↦ ⟨LOrbFib.mkOf C g, c_mk_fib_fin C g⟩) (fun _ _ h ↦ Subtype.ext (c_mk_fib_wd C _ _ (Quotient.sound h))))
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun _ _ hq ↦ c_mk_fib_inj C _ _ (congrArg Subtype.val hq)) h, fun y ↦ let ⟨g, hg⟩ := c_mk_fib_surj C y; ⟨DoubleCoset.mk (LOrb_A_L C) (LOrb_ZK C) g, hg⟩⟩
private lemma c_phi_eq (C : LOrbData Q p σ w_v hw_v x) (g : (baseChangeQuat Q.D L).QuatAdelic) :
    (∏ᶠ w : New.FinPlace L, localDoubleCosetTestFn ((LOrb_ω_L C).comp (New.locIdele w)) (C.S.K_L_loc w) (C.g_L w) (LOrb_pL Q w (g⁻¹ * (baseChangeQuat Q.D L).diagEmb C.δ * galoisAdelic Q.D σ g))) =
    ∏ᶠ u : New.FinPlace F, LOrbFib.t C u ((c_e_dc C (DoubleCoset.mk (LOrb_A_L C) (LOrb_ZK C) g)).1 u) := by
  classical
  have hplc := letI := C.hgal; factLAux_placewise_centralizer_and_ref C.hp C.hdeg C.hσ_ord C.γ C.hreg C.δ C.hnorm
  have htfn := letI := C.hgal; factLAux_testFn_props C.hp C.hdeg C.hσ_ord C.hS_split C.hw_v_uniq C.S C.g_L C.hscal
  let g' := g⁻¹ * (baseChangeQuat Q.D L).diagEmb C.δ * galoisAdelic Q.D σ g; let F_w (w : New.FinPlace L) := localDoubleCosetTestFn ((LOrb_ω_L C).comp (New.locIdele w)) (C.S.K_L_loc w) (C.g_L w) (LOrb_pL Q w g')
  let S_bad : Finset (New.FinPlace L) := C.s_L ∪ ((restricted_prod_K_L C.S).1 g').toFinset
  have hF_one (w) (hw : w ∉ S_bad) : F_w w = 1 := factLFib_htest_one C w (C.hsupp w fun h ↦ hw (Finset.mem_union_left _ h)) (not_not.mp fun h ↦ hw (Finset.mem_union_right _ (((restricted_prod_K_L C.S).1 g').mem_toFinset.mpr h)))
  have ht_eq (u : New.FinPlace F) : LOrbFib.t C u ((c_e_dc C (DoubleCoset.mk (LOrb_A_L C) (LOrb_ZK C) g)).1 u) = ∏ w ∈ S_bad.filter (fun w ↦ w.below F = u), F_w w := by
    change LOrbFib.t C u (LOrbFib.mkOf C g u) = _; by_cases h : LOrb_IsSplit (L := L) u
    · rw [LOrbFib.t_eq_sp h]; dsimp only [LOrbFib.tSp, LOrbFib.mkOf]
      rw [split_doubleCoset_out C.hp.pos (fun y ↦ ∏ i : Fin p, localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (C.S.K'_F_loc u) (LOrb_mL_of C u h i (C.g_L (LOrb_w_of C u h i))) (y i))
        (LOrb_H_sp C u h) (LOrb_ZK_sp C u) (LOrb_δ_u_of C u h) (LOrb_g_sp C u h g) (fun _ hh ↦ hh) (htfn.2 u h (C.w₀ u h) (C.hw_i u h) (C.e u h) (C.he u h)).2.2]
      have hgal_sp := (hplc.2.2 u (C.w₀ u h) (C.hw_i u h) (C.e u h) (C.he u h)).1 g; have hstr := letI := C.hgal; split_place_structure C.S C.hp C.hdeg C.hσ_ord h (C.hw_i u h ⟨0, C.hp.pos⟩)
      rw [Finset.prod_congr rfl (fun i _ ↦ by
        have hgi : LOrb_mL_of C u h i (LOrb_pL Q (LOrb_w_of C u h i) (galoisAdelic Q.D σ g)) = splitShift C.hp.pos (LOrb_g_sp C u h g) i := hgal_sp i
        rw [show ((LOrb_g_sp C u h g)⁻¹ * LOrb_δ_u_of C u h * splitShift C.hp.pos (LOrb_g_sp C u h g)) i = LOrb_mL_of C u h i (LOrb_pL Q (LOrb_w_of C u h i) g') from by
          have hg' : LOrb_pL Q (LOrb_w_of C u h i) g' = (LOrb_pL Q (LOrb_w_of C u h i) g)⁻¹ * LOrb_δ_w C (LOrb_w_of C u h i) * LOrb_pL Q (LOrb_w_of C u h i) (galoisAdelic Q.D σ g) := by dsimp only [g', LOrb_pL, LOrb_δ_w]; simp only [map_mul, map_inv]
          rw [hg', map_mul, map_mul, map_inv, hgi]; rfl,
          ← (htfn.2 u h (C.w₀ u h) (C.hw_i u h) (C.e u h) (C.he u h)).2.1 i (LOrb_pL Q (LOrb_w_of C u h i) g')]),
        ← Finset.prod_image (f := F_w) (g := LOrb_w_of C u h) (fun a _ b _ hab ↦ hstr.2.1 hab)]
      exact (Finset.prod_subset (fun w hw ↦ by obtain ⟨i, hi⟩ := hstr.2.2.1 w (Finset.mem_filter.mp hw).2; rw [Function.iterate_zero_apply] at hi; exact hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
        fun w hw hnw ↦ hF_one w fun hS ↦ hnw (Finset.mem_filter.mpr ⟨hS, by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact C.hw_i u h i⟩)).symm
    · rw [LOrbFib.t_eq_ns h]; dsimp only [LOrbFib.tNs, LOrbFib.mkOf]
      rw [factLFib_fun_doubleCoset_out (Matrix.GeneralLinearGroup.map (LOrb_σ_loc_ns C u h)) (localDoubleCosetTestFn ((LOrb_ω_L C).comp (New.locIdele (LOrb_w_ns C u h))) (C.S.K_L_loc (LOrb_w_ns C u h)) (C.g_L (LOrb_w_ns C u h)))
        (LOrb_H_ns C u h) (LOrb_ZK_ns C u h) (LOrb_δ_w C (LOrb_w_ns C u h)) (LOrb_pL Q (LOrb_w_ns C u h) g) (fun _ hh ↦ hh) (htfn.1 (LOrb_w_ns C u h) (LOrb_hw_fix_ns C u h))]
      have hgal_ns := (hplc.2.1 u (LOrb_w_ns C u h) (LOrb_hw_ns C u h) (LOrb_hw_fix_ns C u h)).1 g
      rw [show localDoubleCosetTestFn ((LOrb_ω_L C).comp (New.locIdele (LOrb_w_ns C u h))) (C.S.K_L_loc (LOrb_w_ns C u h)) (C.g_L (LOrb_w_ns C u h))
          ((LOrb_pL Q (LOrb_w_ns C u h) g)⁻¹ * LOrb_δ_w C (LOrb_w_ns C u h) * Matrix.GeneralLinearGroup.map (LOrb_σ_loc_ns C u h) (LOrb_pL Q (LOrb_w_ns C u h) g)) = F_w (LOrb_w_ns C u h)
        from congrArg (localDoubleCosetTestFn _ _ _) (by dsimp only [g', LOrb_pL, LOrb_δ_w]; simp only [map_mul, map_inv, ← hgal_ns])]
      by_cases hw_bad : LOrb_w_ns C u h ∈ S_bad
      · rw [show S_bad.filter (fun w ↦ w.below F = u) = {LOrb_w_ns C u h} from Finset.ext fun w ↦ ⟨fun hw ↦ Finset.mem_singleton.mpr (LOrb_huniq_ns C u h w (Finset.mem_filter.mp hw).2), fun heq ↦ by rw [Finset.mem_singleton.mp heq]; exact Finset.mem_filter.mpr ⟨hw_bad, LOrb_hw_ns C u h⟩⟩, Finset.prod_singleton]
      · rw [Finset.filter_eq_empty_iff.mpr fun w hw hbw ↦ hw_bad (by rw [← LOrb_huniq_ns C u h w hbw]; exact hw), Finset.prod_empty, hF_one _ hw_bad]
  rw [finprod_eq_prod_of_mulSupport_subset F_w (s := S_bad) (fun w hw ↦ by_contra fun hn ↦ hw (hF_one w hn)), ← Finset.prod_fiberwise_of_maps_to (t := S_bad.image (fun w ↦ w.below F)) (fun w hw ↦ Finset.mem_image_of_mem _ hw),
    finprod_eq_prod_of_mulSupport_subset _ (s := S_bad.image (fun w ↦ w.below F)) (fun u hu ↦ by_contra fun hnu ↦ hu (by rw [ht_eq, Finset.prod_eq_one]; intro w hw; exact absurd (Finset.mem_image.mpr ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩) hnu))]
  exact Finset.prod_congr rfl fun u _ ↦ (ht_eq u).symm
private lemma c_idx (C : LOrbData Q p σ w_v hw_v x) (g : (baseChangeQuat Q.D L).QuatAdelic) :
    let S_g := (ConjAct.toConjAct g • LOrb_ZK C).subgroupOf (LOrb_A_L C); let T₀_A := (LOrb_T₀_L C).subgroupOf (LOrb_A_L C)
    0 < T₀_A.relIndex S_g ∧ 0 < S_g.relIndex T₀_A ∧ ((T₀_A.relIndex S_g : ℂ)⁻¹ * (S_g.relIndex T₀_A : ℂ)) = ∏ᶠ u, LOrbFib.w C u ((c_e_dc C (DoubleCoset.mk (LOrb_A_L C) (LOrb_ZK C) g)).1 u) := by
  classical
  have hplc := letI := C.hgal; factLAux_placewise_centralizer_and_ref C.hp C.hdeg C.hσ_ord C.γ C.hreg C.δ C.hnorm
  have hunit := letI := C.hgal; factLAux_unit_disc_support_L C.hp C.hdeg C.hσ_ord
  intro S_g T₀_A; let S_g_F := S_g.comap (factLFib_e_A C).toMonoidHom; let T₀_F_A := (LOrb_T₀_F C).subgroupOf (LOrb_A_F C)
  have hmap_idx (X Y : Subgroup (LOrb_A_F C)) : (X.map (factLFib_e_A C).toMonoidHom).relIndex (Y.map (factLFib_e_A C).toMonoidHom) = X.relIndex Y := Subgroup.relIndex_map_map_of_injective _ _ (factLFib_e_A C).injective
  have hTA_eq : T₀_A.relIndex S_g = T₀_F_A.relIndex S_g_F := by rw [show T₀_A = T₀_F_A.map (factLFib_e_A C).toMonoidHom from factLFib_sub_map C (LOrb_T₀_F C), show S_g = S_g_F.map (factLFib_e_A C).toMonoidHom from (Subgroup.map_comap_eq_self_of_surjective (factLFib_e_A C).surjective _).symm, hmap_idx]
  have hSA_eq : S_g.relIndex T₀_A = S_g_F.relIndex T₀_F_A := by rw [show T₀_A = T₀_F_A.map (factLFib_e_A C).toMonoidHom from factLFib_sub_map C (LOrb_T₀_F C), show S_g = S_g_F.map (factLFib_e_A C).toMonoidHom from (Subgroup.map_comap_eq_self_of_surjective (factLFib_e_A C).surjective _).symm, hmap_idx]
  let diag (u : New.FinPlace F) : GL (Fin 2) (New.LocField u) →* Fin p → GL (Fin 2) (New.LocField u) := MonoidHom.pi fun _ ↦ MonoidHom.id _
  have hdiag_inj (u) : Function.Injective (diag u) := fun _ _ h ↦ congrFun h ⟨0, C.hp.pos⟩
  have hι_inj {u : New.FinPlace F} {w : New.FinPlace L} (hw : w.below F = u) : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin 2) (New.locMap (algebraMap F L) hw)) :=
    fun _ _ h ↦ Units.ext (Matrix.ext fun r c ↦ (New.locMap (algebraMap F L) hw).injective (by simpa [Matrix.GeneralLinearGroup.map_apply] using congrArg (fun M : GL (Fin 2) (New.LocField w) ↦ M.val r c) h))
  let H_u (u : New.FinPlace F) := locCentralizer (LOrb_γ_u C u); let T₀_u (u : New.FinPlace F) := locCompactModCenter (LOrb_γ_u C u)
  let S_u (u : New.FinPlace F) : Subgroup (GL (Fin 2) (New.LocField u)) :=
    if h : LOrb_IsSplit (L := L) u then H_u u ⊓ (ConjAct.toConjAct (LOrb_g_sp C u h g) • LOrb_ZK_sp C u).comap (diag u)
    else H_u u ⊓ (ConjAct.toConjAct (LOrb_pL Q (LOrb_w_ns C u h) g) • LOrb_ZK_ns C u h).comap (Matrix.GeneralLinearGroup.map (n := Fin 2) (New.locMap (algebraMap F L) (LOrb_hw_ns C u h)))
  have hA_iff (a : Q.D.QuatAdelic) : a ∈ LOrb_A_F C ↔ ∀ u, LOrb_pF Q u a ∈ H_u u :=
    ⟨fun ha u ↦ by change (LOrb_pF Q u a)⁻¹ * LOrb_γ_u C u * LOrb_pF Q u a = LOrb_γ_u C u; have h1 := congrArg (LOrb_pF Q u) ha; dsimp only [LOrb_pF, LOrb_γ_u] at h1 ⊢; simpa only [MonoidHom.id_apply, map_mul, map_inv] using h1,
     fun ha ↦ factLFib_evalAt_joint_inj Q.D fun u ↦ Units.map_injective (f := (Q.φ u).toMonoidHom) (Q.φ u).injective <| by have hu : (LOrb_pF Q u a)⁻¹ * LOrb_γ_u C u * LOrb_pF Q u a = LOrb_γ_u C u := ha u; dsimp only [LOrb_pF, LOrb_γ_u] at hu; rw [MonoidHom.id_apply, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv]; exact hu⟩
  have hSA_iff (a : LOrb_A_F C) : a ∈ S_g_F ↔ ∀ u, LOrb_pF Q u a.1 ∈ S_u u := by
    change LOrb_bc Q L a.1 ∈ ConjAct.toConjAct g • LOrb_ZK C ↔ _; rw [factLFib_mem_conj_smul_iff, factLFib_zk_L_mem_iff C.S]; constructor
    · intro hw u; dsimp only [S_u]; split_ifs with h
      · rw [Subgroup.mem_inf, Subgroup.mem_comap, factLFib_mem_conj_smul_iff]; dsimp only [LOrb_ZK_sp]; rw [factLFib_zk_pi_sup_eq]
        refine ⟨(hA_iff a.1).mp a.2 u, fun i _ ↦ ?_⟩
        have hi := (factLFib_hmL_ZK_iff C u h i _).mpr (hw (LOrb_w_of C u h i)); dsimp only [LOrb_pL, LOrb_bc] at hi; simp only [map_mul, map_inv] at hi
        have hbc := hplc.1 u (LOrb_w_of C u h i) (C.hw_i u h i) a.1; dsimp only at hbc; rw [hbc] at hi
        simp only [factLFib_hmL_locMap] at hi; exact hi
      · rw [Subgroup.mem_inf, Subgroup.mem_comap, factLFib_mem_conj_smul_iff]
        have hi := hw (LOrb_w_ns C u h); dsimp only [LOrb_pL, LOrb_bc] at hi; simp only [map_mul, map_inv] at hi
        have hbc := hplc.1 u (LOrb_w_ns C u h) (LOrb_hw_ns C u h) a.1; dsimp only at hbc; rw [hbc] at hi; exact ⟨(hA_iff a.1).mp a.2 u, hi⟩
    · intro hu w; suffices ∀ (u : New.FinPlace F) (w' : New.FinPlace L), w'.below F = u → LOrb_pL Q w' (g⁻¹ * LOrb_bc Q L a.1 * g) ∈ locCenter w' ⊔ C.S.K_L_loc w' from this (w.below F) w rfl
      intro u w' hw_eq; by_cases h : LOrb_IsSplit (L := L) u
      · obtain ⟨i, hi⟩ := (letI := C.hgal; split_place_structure C.S C.hp C.hdeg C.hσ_ord h (C.hw_i u h ⟨0, C.hp.pos⟩)).2.2.1 w' hw_eq; rw [Function.iterate_zero_apply] at hi; have hi' : w' = LOrb_w_of C u h i := hi.symm; subst hi'
        have hu' := hu u; dsimp only [S_u] at hu'; rw [dite_eq_left h, Subgroup.mem_inf, Subgroup.mem_comap, factLFib_mem_conj_smul_iff] at hu'; dsimp only [LOrb_ZK_sp] at hu'; rw [factLFib_zk_pi_sup_eq] at hu'
        have hmem := hu'.2 i (Set.mem_univ i); rw [← factLFib_hmL_ZK_iff C u h i]; dsimp only [LOrb_pL, LOrb_bc]; simp only [map_mul, map_inv]
        have hbc := hplc.1 u (LOrb_w_of C u h i) (C.hw_i u h i) a.1; dsimp only at hbc; rw [hbc]; simp only [factLFib_hmL_locMap]; exact hmem
      · have hu' := hu u; dsimp only [S_u] at hu'; rw [dite_eq_right h, Subgroup.mem_inf, Subgroup.mem_comap, factLFib_mem_conj_smul_iff] at hu'
        have hweq := LOrb_huniq_ns C u h w' hw_eq; subst hweq; dsimp only [LOrb_pL, LOrb_bc]; simp only [map_mul, map_inv]
        have hbc := hplc.1 u (LOrb_w_ns C u h) (LOrb_hw_ns C u h) a.1; dsimp only at hbc; rw [hbc]; exact hu'.2
  let U_idx := factLFib_U₀ C ∪ ((restricted_prod_K_L C.S).1 g).toFinset.image (fun w ↦ w.below F)
  have h_eq_out (u) (hu : u ∉ U_idx) : T₀_u u = S_u u := by
    obtain ⟨huS, huR, _, hγ_mem, hδ_mem, hdisc⟩ := factLFib_hU₀_disc C (fun h ↦ hu (Finset.mem_union_left _ h)); have hun := C.S.unram_off_SL u huS huR
    have hg_mem (w) (hw : w.below F = u) : LOrb_pL Q w g ∈ locMaxCompact w := (hun.2.1 w hw).2 ▸ not_not.mp fun hn ↦ hu (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, ((restricted_prod_K_L C.S).1 g).mem_toFinset.mpr hn, hw⟩))
    dsimp only [S_u]; split_ifs with h
    · obtain ⟨_, hsp_n, hsp_c, hsp_t⟩ := hplc.2.2 u (C.w₀ u h) (C.hw_i u h) (C.e u h) (C.he u h)
      have hunit2 := (hunit.2 u (LOrb_δ_u_of C u h) (fun i ↦ by rw [← hun.1, factLFib_hmL_K_iff C u h i, (hun.2.1 _ (C.hw_i u h i)).2]; exact hδ_mem _ (C.hw_i u h i)) (hsp_n.symm ▸ hdisc)).1
      have hg_zk : LOrb_g_sp C u h g ∈ LOrb_ZK_sp C u := by dsimp only [LOrb_ZK_sp]; rw [factLFib_zk_pi_sup_eq]; exact fun i _ ↦ Subgroup.mem_sup_right ((factLFib_hmL_K_iff C u h i _).mpr ((hun.2.1 _ (C.hw_i u h i)).2 ▸ hg_mem _ (C.hw_i u h i)))
      apply Subgroup.map_injective (hdiag_inj u); rw [factLFib_smul_self hg_zk, factLFib_map_inf_comap, ← hsp_c, show LOrb_ZK_sp C u = Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊔ Subgroup.pi Set.univ (fun _ : Fin p ↦ locMaxCompact u) by simp [LOrb_ZK_sp, hun.1], hunit2, hsp_t]
    · obtain ⟨_, hns_n, hns_c, hns_t⟩ := hplc.2.1 u (LOrb_w_ns C u h) (LOrb_hw_ns C u h) (LOrb_hw_fix_ns C u h)
      have hunit1 := (hunit.1 u (LOrb_w_ns C u h) (LOrb_hw_ns C u h) (hun.2.2.resolve_left (fun ⟨hw1, _⟩ ↦ h hw1) _ (LOrb_hw_ns C u h)) (LOrb_hw_fix_ns C u h) (LOrb_γ_u C u) (LOrb_δ_w C (LOrb_w_ns C u h)) hγ_mem (hδ_mem _ (LOrb_hw_ns C u h)) hdisc hns_n hns_c hns_t).1
      have hg_zk : LOrb_pL Q (LOrb_w_ns C u h) g ∈ LOrb_ZK_ns C u h := Subgroup.mem_sup_right ((hun.2.1 _ (LOrb_hw_ns C u h)).2 ▸ hg_mem _ (LOrb_hw_ns C u h))
      apply Subgroup.map_injective (hι_inj (LOrb_hw_ns C u h)); rw [factLFib_smul_self hg_zk, factLFib_map_inf_comap, ← hns_c, show LOrb_ZK_ns C u h = locCenter (LOrb_w_ns C u h) ⊔ locMaxCompact (LOrb_w_ns C u h) by rw [LOrb_ZK_ns, (hun.2.1 _ (LOrb_hw_ns C u h)).2], hunit1, hns_t]
  have hidx_pos (u) : 0 < (T₀_u u).relIndex (S_u u) ∧ 0 < (S_u u).relIndex (T₀_u u) := by
    dsimp only [S_u]; split_ifs with h
    · obtain ⟨_, hsp_n, hsp_c, hsp_t⟩ := hplc.2.2 u (C.w₀ u h) (C.hw_i u h) (C.e u h) (C.he u h)
      rw [← Subgroup.relIndex_map_map_of_injective _ _ (hdiag_inj u), ← Subgroup.relIndex_map_map_of_injective _ _ (hdiag_inj u), factLFib_map_inf_comap, ← hsp_c, ← hsp_t]
      exact (splitTwistedOrbitalSum_support_finite_and_commensurable C.hp.pos (LOrb_δ_u_of C u h) (hsp_n.symm ▸ factLFib_hreg_u C u) (C.S.K'_F_loc u) ((isOpen_isCompact_K_loc C.S).1 u).1 ((isOpen_isCompact_K_loc C.S).1 u).2 (fun _ ↦ 1)).2 (LOrb_g_sp C u h g)
    · obtain ⟨_, hns_n, hns_c, hns_t⟩ := hplc.2.1 u (LOrb_w_ns C u h) (LOrb_hw_ns C u h) (LOrb_hw_fix_ns C u h)
      rw [← Subgroup.relIndex_map_map_of_injective _ _ (hι_inj (LOrb_hw_ns C u h)), ← Subgroup.relIndex_map_map_of_injective _ _ (hι_inj (LOrb_hw_ns C u h)), factLFib_map_inf_comap, ← hns_c, ← hns_t]
      exact (letI := C.hgal; localTwistedOrbitalSum_support_finite_and_commensurable (LOrb_hw_ns C u h) C.hp C.hdeg σ C.hσ_ord (LOrb_hw_fix_ns C u h) (LOrb_γ_u C u) (LOrb_δ_w C (LOrb_w_ns C u h)) hns_n (factLFib_hreg_u C u) (C.S.K_L_loc (LOrb_w_ns C u h)) ((isOpen_isCompact_K_loc C.S).2 (LOrb_w_ns C u h)).1 ((isOpen_isCompact_K_loc C.S).2 (LOrb_w_ns C u h)).2 1).2 (LOrb_pL Q (LOrb_w_ns C u h) g)
  have h_loc_w (u) : (((T₀_u u).relIndex (S_u u) : ℂ)⁻¹ * ((S_u u).relIndex (T₀_u u) : ℂ)) = LOrbFib.w C u ((c_e_dc C (DoubleCoset.mk (LOrb_A_L C) (LOrb_ZK C) g)).1 u) := by
    change _ = LOrbFib.w C u (LOrbFib.mkOf C g u); by_cases h : LOrb_IsSplit (L := L) u
    · rw [LOrbFib.w_eq_sp h]; dsimp only [LOrbFib.wSp, LOrbFib.mkOf, S_u]; rw [dite_eq_left h]; obtain ⟨_, _, hsp_c, hsp_t⟩ := hplc.2.2 u (C.w₀ u h) (C.hw_i u h) (C.e u h) (C.he u h)
      rw [← Subgroup.relIndex_map_map_of_injective _ _ (hdiag_inj u), ← Subgroup.relIndex_map_map_of_injective _ _ (hdiag_inj u), factLFib_map_inf_comap, ← hsp_c, ← hsp_t, factLFib_doubleCoset_relIndex_congr _ _ (factLFib_twisted_comm_of_map (factLFib_hreg_u C u) hsp_c) (DoubleCoset.out_eq' _).symm]
    · rw [LOrbFib.w_eq_ns h]; dsimp only [LOrbFib.wNs, LOrbFib.mkOf, S_u]; rw [dite_eq_right h]; obtain ⟨_, _, hns_c, hns_t⟩ := hplc.2.1 u (LOrb_w_ns C u h) (LOrb_hw_ns C u h) (LOrb_hw_fix_ns C u h)
      rw [← Subgroup.relIndex_map_map_of_injective _ _ (hι_inj (LOrb_hw_ns C u h)), ← Subgroup.relIndex_map_map_of_injective _ _ (hι_inj (LOrb_hw_ns C u h)), factLFib_map_inf_comap, ← hns_c, ← hns_t, factLFib_doubleCoset_relIndex_congr _ _ (factLFib_twisted_comm_of_map (factLFib_hreg_u C u) hns_c) (DoubleCoset.out_eq' _).symm]
  have h1 := factLFib_relIndex_restricted_prod C.S (LOrb_A_F C) H_u T₀_u S_u hA_iff (fun u ↦ by dsimp only [S_u]; split_ifs <;> exact inf_le_left) T₀_F_A S_g_F (fun a ↦ ⟨fun h u ↦ h.2 u, fun h ↦ ⟨a.2, h⟩⟩) hSA_iff U_idx h_eq_out
  have h2 := factLFib_relIndex_restricted_prod C.S (LOrb_A_F C) H_u S_u T₀_u hA_iff (fun u ↦ sup_le inf_le_right ((Subgroup.closure_le _).mpr fun _ h ↦ h.1)) S_g_F T₀_F_A hSA_iff (fun a ↦ ⟨fun h u ↦ h.2 u, fun h ↦ ⟨a.2, h⟩⟩) U_idx (fun u hu ↦ (h_eq_out u hu).symm)
  rw [hTA_eq, hSA_eq, h1, h2]; refine ⟨Finset.prod_pos fun u _ ↦ (hidx_pos u).1, Finset.prod_pos fun u _ ↦ (hidx_pos u).2, ?_⟩
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]; simp_rw [h_loc_w]
  exact (finprod_eq_prod_of_mulSupport_subset _ (s := U_idx) fun u hu ↦ by_contra fun hnu ↦ hu (by rw [← h_loc_w u, h_eq_out u hnu, Subgroup.relIndex_self, Nat.cast_one, inv_one, mul_one])).symm
private lemma c_supp_in (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (_ : u ∈ factLFib_U₀ C) : {q : LOrbFib C u | LOrbFib.t C u q ≠ 0}.Finite := by
  have hplc := letI := C.hgal; factLAux_placewise_centralizer_and_ref C.hp C.hdeg C.hσ_ord C.γ C.hreg C.δ C.hnorm
  by_cases h : LOrb_IsSplit (L := L) u
  · exact ((splitTwistedOrbitalSum_support_finite_and_commensurable C.hp.pos (LOrb_δ_u_of C u h) ((hplc.2.2 u (C.w₀ u h) (C.hw_i u h) (C.e u h) (C.he u h)).2.1.symm ▸ factLFib_hreg_u C u)
      (C.S.K'_F_loc u) ((isOpen_isCompact_K_loc C.S).1 u).1 ((isOpen_isCompact_K_loc C.S).1 u).2 (fun i ↦ LOrb_mL_of C u h i (C.g_L (LOrb_w_of C u h i)))).1.preimage
      (LOrbFib.equivSp C u h).symm.injective.injOn).subset fun q hq j ↦ by
        rw [Set.mem_ofPred_eq, LOrbFib.t_eq_sp h] at hq; simpa [LOrbFib.equivSp, splitShift] using exists_of_localDoubleCosetTestFn_ne_zero (Finset.prod_ne_zero_iff.mp hq j (Finset.mem_univ j))
  · exact ((letI := C.hgal; localTwistedOrbitalSum_support_finite_and_commensurable (LOrb_hw_ns C u h) C.hp C.hdeg σ C.hσ_ord (LOrb_hw_fix_ns C u h) (LOrb_γ_u C u) (LOrb_δ_w C (LOrb_w_ns C u h))
      (hplc.2.1 u (LOrb_w_ns C u h) (LOrb_hw_ns C u h) (LOrb_hw_fix_ns C u h)).2.1 (factLFib_hreg_u C u) (C.S.K_L_loc (LOrb_w_ns C u h)) ((isOpen_isCompact_K_loc C.S).2 (LOrb_w_ns C u h)).1
      ((isOpen_isCompact_K_loc C.S).2 (LOrb_w_ns C u h)).2 (C.g_L (LOrb_w_ns C u h))).1.preimage (LOrbFib.equivNs C u h).symm.injective.injOn).subset fun q hq ↦ by
        rw [Set.mem_ofPred_eq, LOrbFib.t_eq_ns h] at hq; exact exists_of_localDoubleCosetTestFn_ne_zero hq
private lemma c_supp_out (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (hu : u ∉ factLFib_U₀ C) :
    (∀ q : LOrbFib C u, LOrbFib.t C u q ≠ 0 → q = LOrbFib.base C u) ∧ LOrbFib.w C u (LOrbFib.base C u) = 1 ∧ LOrbFib.t C u (LOrbFib.base C u) = 1 := by
  have hplc := letI := C.hgal; factLAux_placewise_centralizer_and_ref C.hp C.hdeg C.hσ_ord C.γ C.hreg C.δ C.hnorm
  have htfn := letI := C.hgal; factLAux_testFn_props C.hp C.hdeg C.hσ_ord C.hS_split C.hw_v_uniq C.S C.g_L C.hscal
  have hunit := letI := C.hgal; factLAux_unit_disc_support_L C.hp C.hdeg C.hσ_ord
  obtain ⟨huS, huR, hg_out, hγ_mem, hδ_mem, hdisc⟩ := factLFib_hU₀_disc C hu; have hun := C.S.unram_off_SL u huS huR
  by_cases h : LOrb_IsSplit (L := L) u
  · obtain ⟨_, hsp_n, hsp_c, _⟩ := hplc.2.2 u (C.w₀ u h) (C.hw_i u h) (C.e u h) (C.he u h)
    obtain ⟨hsp_inf, hsp_uniq⟩ := hunit.2 u (LOrb_δ_u_of C u h) (fun i ↦ by rw [← hun.1, factLFib_hmL_K_iff C u h i, (hun.2.1 _ (C.hw_i u h i)).2]; exact hδ_mem _ (C.hw_i u h i)) (hsp_n.symm ▸ hdisc)
    have hZK_eq : LOrb_ZK_sp C u = Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊔ Subgroup.pi Set.univ (fun _ : Fin p ↦ locMaxCompact u) := by simp [LOrb_ZK_sp, hun.1]
    refine ⟨fun q hq ↦ ?_, ?_, ?_⟩
    · rw [LOrbFib.t_eq_sp h] at hq
      have hq' := hsp_uniq (q.sp h).out fun i ↦ by
        obtain ⟨z, hz⟩ := exists_of_localDoubleCosetTestFn_ne_zero (Finset.prod_ne_zero_iff.mp hq i (Finset.mem_univ i))
        rw [C.hsupp _ (hg_out _ (C.hw_i u h i)), map_one] at hz; simp only [hun.1] at hz
        obtain ⟨k₁, hk₁, k₂, hk₂, he⟩ := testFnAux_mem_doubleCoset.mp hz
        exact (locCenter_sup_maxCompact_mem_iff _).mpr ⟨z, by have he' : (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * (((q.sp h).out i)⁻¹ * LOrb_δ_u_of C u h i * (q.sp h).out ⟨(i.1 + 1) % p, Nat.mod_lt _ C.hp.pos⟩) = k₁ * 1 * k₂ := he; rw [he', mul_one]; exact mul_mem hk₁ hk₂⟩
      rw [← hZK_eq, DoubleCoset.out_eq'] at hq'; exact LOrbFib.ext_sp h hq'
    · rw [LOrbFib.w_eq_sp h]; dsimp only [LOrbFib.wSp, LOrbFib.base]
      rw [factLFib_doubleCoset_relIndex_congr _ _ (factLFib_twisted_comm_of_map (factLFib_hreg_u C u) hsp_c) (DoubleCoset.out_eq' _), map_one, one_smul, hZK_eq, hsp_inf, Subgroup.relIndex_self]; simp
    · rw [LOrbFib.t_eq_sp h]; dsimp only [LOrbFib.tSp, LOrbFib.base]
      rw [split_doubleCoset_out C.hp.pos (fun y ↦ ∏ i : Fin p, localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (C.S.K'_F_loc u) (LOrb_mL_of C u h i (C.g_L (LOrb_w_of C u h i))) (y i))
        (LOrb_H_sp C u h) (LOrb_ZK_sp C u) (LOrb_δ_u_of C u h) 1 (fun _ hx ↦ hx) (htfn.2 u h (C.w₀ u h) (C.hw_i u h) (C.e u h) (C.he u h)).2.2, inv_one, one_mul, show splitShift C.hp.pos 1 = 1 from rfl, mul_one]
      exact Finset.prod_eq_one fun i _ ↦ by rw [← (htfn.2 u h (C.w₀ u h) (C.hw_i u h) (C.e u h) (C.he u h)).2.1 i (LOrb_δ_w C (LOrb_w_of C u h i))]; exact factLFib_htest_one C _ (C.hsupp _ (hg_out _ (C.hw_i u h i))) ((hun.2.1 _ (C.hw_i u h i)).2 ▸ hδ_mem _ (C.hw_i u h i))
  · obtain ⟨_, hns_n, hns_c, hns_t⟩ := hplc.2.1 u (LOrb_w_ns C u h) (LOrb_hw_ns C u h) (LOrb_hw_fix_ns C u h)
    obtain ⟨hns_inf, hns_uniq⟩ := hunit.1 u (LOrb_w_ns C u h) (LOrb_hw_ns C u h) (hun.2.2.resolve_left (fun ⟨hw1, _⟩ ↦ h hw1) _ (LOrb_hw_ns C u h)) (LOrb_hw_fix_ns C u h)
      (LOrb_γ_u C u) (LOrb_δ_w C (LOrb_w_ns C u h)) hγ_mem (hδ_mem _ (LOrb_hw_ns C u h)) hdisc hns_n hns_c hns_t
    have hZK_eq : LOrb_ZK_ns C u h = locCenter (LOrb_w_ns C u h) ⊔ locMaxCompact (LOrb_w_ns C u h) := by rw [LOrb_ZK_ns, (hun.2.1 _ (LOrb_hw_ns C u h)).2]
    refine ⟨fun q hq ↦ ?_, ?_, ?_⟩
    · rw [LOrbFib.t_eq_ns h] at hq
      have hq' := hns_uniq (q.ns h).out <| by
        obtain ⟨z, hz⟩ := exists_of_localDoubleCosetTestFn_ne_zero hq; have hKeq := (hun.2.1 _ (LOrb_hw_ns C u h)).2
        rw [C.hsupp _ (hg_out _ (LOrb_hw_ns C u h))] at hz; simp only [hKeq] at hz
        obtain ⟨k₁, hk₁, k₂, hk₂, he⟩ := testFnAux_mem_doubleCoset.mp hz; exact (locCenter_sup_maxCompact_mem_iff _).mpr ⟨z, by rw [he, mul_one]; exact mul_mem hk₁ hk₂⟩
      rw [← hZK_eq, DoubleCoset.out_eq'] at hq'; exact LOrbFib.ext_ns h hq'
    · rw [LOrbFib.w_eq_ns h]; dsimp only [LOrbFib.wNs, LOrbFib.base]
      rw [factLFib_doubleCoset_relIndex_congr _ _ (factLFib_twisted_comm_of_map (factLFib_hreg_u C u) hns_c) (DoubleCoset.out_eq' _), map_one, one_smul, hZK_eq, hns_inf, Subgroup.relIndex_self]; simp
    · rw [LOrbFib.t_eq_ns h]; dsimp only [LOrbFib.tNs, LOrbFib.base]
      rw [factLFib_fun_doubleCoset_out (Matrix.GeneralLinearGroup.map (LOrb_σ_loc_ns C u h)) (localDoubleCosetTestFn ((LOrb_ω_L C).comp (New.locIdele (LOrb_w_ns C u h))) (C.S.K_L_loc (LOrb_w_ns C u h)) (C.g_L (LOrb_w_ns C u h)))
        (LOrb_H_ns C u h) (LOrb_ZK_ns C u h) (LOrb_δ_w C (LOrb_w_ns C u h)) 1 (fun _ hx ↦ hx) (htfn.1 (LOrb_w_ns C u h) (LOrb_hw_fix_ns C u h)), inv_one, one_mul, map_one, mul_one]
      exact factLFib_htest_one C _ (C.hsupp _ (hg_out _ (LOrb_hw_ns C u h))) ((hun.2.1 _ (LOrb_hw_ns C u h)).2 ▸ hδ_mem _ (LOrb_hw_ns C u h))

/-- **Global-to-local twisted orbital factorization on `L`** for `N_σ(δ) = γ`. -/
theorem factL_globalTwistedOrbitalSum_eq_vol_mul_finprod_L (hp : p.Prime) [IsGalois F L]
    (hdeg : Module.finrank F L = p) (hσ_ord : orderOf σ = p)
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (S : TwistedTraceSetup Q p σ w_v hw_v x) (s_L : Finset (New.FinPlace L))
    (g_L : ∀ w : New.FinPlace L, GL (Fin 2) (New.LocField w)) (hsupp : ∀ w, w ∉ s_L → g_L w = 1)
    (hscal : ∀ (w : New.FinPlace L) (z : (New.LocField w)ˣ),
      let Kw : Set (GL (Fin 2) (New.LocField w)) := S.K_L_loc w
      Matrix.GeneralLinearGroup.scalar (Fin 2) z * g_L w ∈ Kw * {g_L w} * Kw →
        Matrix.GeneralLinearGroup.scalar (Fin 2) z ∈ S.K_L_loc w)
    (γ : Q.D.Carrierˣ) (hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val)
    (δ : (baseChangeQuat Q.D L).Carrierˣ)
    (hnorm : globalTwistedNorm Q.D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ)
    (f_loc : New.FinPlace F → ℂ)
    (h_nonsplit : ∀ (u : New.FinPlace F) (w : New.FinPlace L) (hw : w.below F = u)
      (hw_fix : New.FinPlace.comap σ.toRingHom w = w),
      let σ_loc := New.locMap σ.toRingHom hw_fix
      let δ_w := Units.map (baseChangeFinSplit Q.D (rfl : w.below F = w.below F)
        (Q.φ (w.below F))).toMonoidHom ((baseChangeQuat Q.D L).evalAt w
          ((baseChangeQuat Q.D L).diagEmb δ))
      f_loc u = localTwistedOrbitalSum σ_loc (locTwistedCentralizer σ_loc δ_w)
        (locTwistedCompactModCenter σ_loc δ_w) (S.K_L_loc w)
        (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele u)).comp (localNormAt hw))
          (S.K_L_loc w) (g_L w)) δ_w)
    (h_split : ∀ u : New.FinPlace F,
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u) →
      ∃ (w₀ : New.FinPlace L)
        (hw_i : ∀ i : Fin p, ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀).below F = u)
        (e : ∀ i : Fin p, New.LocField u ≃+*
          New.LocField ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀)),
        (∀ i z, e i z = New.locMap (algebraMap F L) (hw_i i) z) ∧
        let δ_u : Fin p → GL (Fin 2) (New.LocField u) := fun i ↦
          Matrix.GeneralLinearGroup.map (e i).symm.toRingHom
            (Units.map (baseChangeFinSplit Q.D rfl (Q.φ _)).toMonoidHom
              ((baseChangeQuat Q.D L).evalAt ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀)
                ((baseChangeQuat Q.D L).diagEmb δ)))
        let Φ_u : (Fin p → GL (Fin 2) (New.LocField u)) → ℂ := fun g ↦
          ∏ i : Fin p, localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u)
            (Matrix.GeneralLinearGroup.map (e i).symm.toRingHom
              (g_L ((New.FinPlace.comap σ.toRingHom)^[i.1] w₀))) (g i)
        f_loc u = splitTwistedOrbitalSum hp.pos (splitTwistedCentralizer hp.pos δ_u)
          (splitTwistedCompactModCenter hp.pos δ_u)
          (Subgroup.pi Set.univ fun _ : Fin p ↦ S.K'_F_loc u) Φ_u δ_u) :
    let D_L := baseChangeQuat Q.D L
    let ω_L := Q.ω.comp (Units.map (New.adeleNorm F L))
    let ZK : Subgroup D_L.QuatAdelic := D_L.scalarAdelic.range ⊔ S.K_L
    let H_δ : Subgroup D_L.QuatAdelic :=
      (globalTwistedCent D_L (galoisCarrier Q.D σ) δ).map D_L.diagEmb
    let Z_δ : Subgroup D_L.QuatAdelic :=
      (globalTwistedCent D_L (galoisCarrier Q.D σ) δ ⊓ quatCenterSubgroup D_L).map D_L.diagEmb
    (∑ᶠ y : DoubleCoset.Quotient (H_δ : Set D_L.QuatAdelic) (ZK : Set D_L.QuatAdelic),
      ((Z_δ.relIndex (H_δ ⊓ (ConjAct.toConjAct y.out • ZK)) : ℂ)⁻¹) *
        ∏ᶠ w : New.FinPlace L, localDoubleCosetTestFn (ω_L.comp (New.locIdele w)) (S.K_L_loc w)
          (g_L w) (Units.map (baseChangeFinSplit Q.D rfl (Q.φ (w.below F))).toMonoidHom
            (D_L.evalAt w (y.out⁻¹ * D_L.diagEmb δ * galoisAdelic Q.D σ y.out)))) =
    quatOrbitalVol Q.D Q.φ γ * ∏ᶠ u : New.FinPlace F, f_loc u := by
  classical
  let C : LOrbData Q p σ w_v hw_v x := ⟨hp, inferInstance, hdeg, hσ_ord, hS_split, hw_v_uniq, S, s_L, g_L, hsupp, hscal, γ, hreg, δ, hnorm, f_loc, h_nonsplit,
    fun u h ↦ (h_split u h).choose, fun u h ↦ (h_split u h).choose_spec.choose, fun u h ↦ (h_split u h).choose_spec.choose_spec.choose,
    fun u h ↦ (h_split u h).choose_spec.choose_spec.choose_spec.1, fun u h ↦ (h_split u h).choose_spec.choose_spec.choose_spec.2⟩
  obtain ⟨hH, hZ, hZ_ZK, hcomm, ⟨h_eq_dc⟩, h_idx_eq⟩ := factLFib_coset_prep C
  have hfin_F := finite_centralizer_classSet Q.D Q.D_def Q.𝒪 Q.K Q.K_open Q.K_le Q.φ γ hreg
  have hmain := factF_abstract_orbital_factorization (LOrb_A_L C) (LOrb_H_δ C) (LOrb_Z_δ C) (LOrb_T₀_L C) (LOrb_ZK C) hH hZ hZ_ZK hcomm
    (@Finite.of_equiv _ _ hfin_F.1 h_eq_dc) (h_idx_eq ▸ hfin_F.2)
    (fun g ↦ ∏ᶠ w : New.FinPlace L, localDoubleCosetTestFn ((LOrb_ω_L C).comp (New.locIdele w)) (S.K_L_loc w) (g_L w) (LOrb_pL Q w (g⁻¹ * (baseChangeQuat Q.D L).diagEmb δ * galoisAdelic Q.D σ g)))
    (LOrbFib C) (LOrbFib.base C) (LOrbFib.w C) (LOrbFib.t C) (c_e_dc C) (c_idx C) (c_phi_eq C) (factLFib_U₀ C) (c_supp_in C) (c_supp_out C)
  rw [show (Nat.card (DoubleCoset.Quotient ((LOrb_H_δ C).subgroupOf (LOrb_A_L C) : Set (LOrb_A_L C)) ((LOrb_T₀_L C).subgroupOf (LOrb_A_L C) : Set (LOrb_A_L C))) : ℂ) /
      (((LOrb_Z_δ C).subgroupOf (LOrb_A_L C)).relIndex ((LOrb_H_δ C).subgroupOf (LOrb_A_L C) ⊓ (LOrb_T₀_L C).subgroupOf (LOrb_A_L C)) : ℂ) = quatOrbitalVol Q.D Q.φ γ
    from by rw [Nat.card_congr h_eq_dc.symm, h_idx_eq]; rfl] at hmain
  refine hmain.trans (congrArg (quatOrbitalVol Q.D Q.φ γ * ·) (finprod_congr fun u ↦ ?_))
  by_cases h : LOrb_IsSplit (L := L) u
  · rw [← finsum_comp_equiv (LOrbFib.equivSp C u h)]
    exact (finsum_congr fun q ↦ by rw [LOrbFib.w_eq_sp h, LOrbFib.t_eq_sp h]; rfl).trans (C.hf_sp u h).symm
  · rw [← finsum_comp_equiv (LOrbFib.equivNs C u h)]
    have hω_eq : (LOrb_ω_L C).comp (New.locIdele (LOrb_w_ns C u h)) = (Q.ω.comp (New.locIdele u)).comp (localNormAt (LOrb_hw_ns C u h)) :=
      MonoidHom.ext fun a ↦ by simp only [MonoidHom.comp_apply, charTrivAux_adeleNorm_locIdele_at (LOrb_hw_ns C u h) a]
    exact (finsum_congr fun q ↦ by rw [LOrbFib.w_eq_ns h, LOrbFib.t_eq_ns h]; dsimp only [LOrbFib.equivNs, Equiv.coe_fn_mk, LOrbFib.wNs, LOrbFib.tNs]; rw [hω_eq]).trans
      (h_nonsplit u (LOrb_w_ns C u h) (LOrb_hw_ns C u h) (LOrb_hw_fix_ns C u h)).symm

end OrbitalFactorizationL
end Lib.HilbertGalois.BaseChange
