module

public import Lib.HilbertGalois.Quaternion.IndefQuatDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeDefs
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferHeckeAway
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Convolution-to-Hecke operator bridges and `AwayIntAt` invariance

Connects `quatConvOp`/`indefConvOp` with `awayHeckeT`/`awayHeckeS` to `quatHeckeT`/
`indefQuatHeckeT` and right translation by `awayDiagS`, and proves `AwayIntAt` stability
under `grpConv`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
  DoubleCoset
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

private lemma quatAdelic_ext_op {D : QuatAlg F} {x y : D.QuatAdelic}
    (h : ∀ w : New.FinPlace F, D.evalAt w x = D.evalAt w y) : x = y :=
  Units.ext <| QuaternionAlgebra.ext
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).re) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imI) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imJ) (h w))
    (by ext1 w; exact congrArg (fun u : (D.atFinPlace w)ˣ ↦ (u : D.atFinPlace w).imK) (h w))

private lemma evalAt_awayProd_ne_v₀ {D : QuatAlg F} {v₀ q : New.FinPlace F} (hq : q ≠ v₀)
    (g : D.QuatAdelic) :
    D.evalAt q (quatProductEquiv D v₀ g).1.1 = D.evalAt q g := by
  have h := congrArg (D.evalAt q) ((quatProductEquiv D v₀).left_inv g).symm
  change D.evalAt q g = D.evalAt q ((quatProductEquiv D v₀ g).1.1 *
    D.singleQuatUnit v₀ (D.evalAt v₀ g)) at h
  rw [map_mul, evalAt_singleQuatUnit_ne'' D hq, mul_one] at h
  exact h.symm

lemma indefTestFn_awayHeckeT_eq_doubleCoset {D_inf D_v₀ : QuatAlg F} {v₀ : New.FinPlace F}
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀) (𝒪₀ : D_v₀.QuatOrder) (m : ℕ)
    {w : New.FinPlace F} (hw : w ≠ v₀) (hwS : w ∉ S) (g : D_v₀.QuatAdelic) :
    indefTestFn iso (awayHeckeT D_inf v₀ φ_inf K₀ w hw) (grpInd (divCongruence D_v₀ 𝒪₀ v₀ m)) g =
      if g ∈ doubleCoset (awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw)).1
          (indefLevelSubgroup iso 𝒪₀ m : Set _) (indefLevelSubgroup iso 𝒪₀ m) then 1 else 0 := by
  let K_indef := indefLevelSubgroup iso 𝒪₀ m
  let g₀ := (awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw)).1
  have hK (u : D_v₀.QuatAdelic) : u ∈ K_indef ↔
      (quatProductEquiv D_v₀ v₀ u).1 ∈ indefAwaySubgroup iso ∧
      D_v₀.evalAt v₀ u ∈ divCongruence D_v₀ 𝒪₀ v₀ m :=
    and_congr ⟨fun ⟨x, hxK, hx⟩ ↦ ⟨x, hxK, hx⟩, fun ⟨x, hxK, hx⟩ ↦ ⟨x, hxK, hx⟩⟩ Iff.rfl
  have hg₀_prod : (quatProductEquiv D_v₀ v₀ g₀).1 = awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw) ∧
      D_v₀.evalAt v₀ g₀ = 1 :=
    ⟨Subtype.ext (by
        change g₀ * (D_v₀.singleQuatUnit v₀ (D_v₀.evalAt v₀ g₀))⁻¹ = g₀
        rw [(awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw)).2, map_one, inv_one, mul_one]),
      (awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw)).2⟩
  dsimp only [indefTestFn, grpProdFn]
  rw [iso_awayHeckeT_eq iso 𝒪₀ m hw hwS]
  dsimp only [awayHeckeTAt, grpInd]
  rw [K_away_inf_indefLevel iso 𝒪₀ m]
  dsimp only [g₀] at hK hg₀_prod ⊢
  by_cases hg : g ∈ doubleCoset (awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw)).1 (K_indef : Set _) K_indef
  · obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hg
    have hk₁p := (hK k₁).mp hk₁; have hk₂p := (hK k₂).mp hk₂
    have h1 : (quatProductEquiv D_v₀ v₀
          (k₁ * (awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw)).1 * k₂)).1 =
        (quatProductEquiv D_v₀ v₀ k₁).1 * awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw) *
          (quatProductEquiv D_v₀ v₀ k₂).1 := by
      rw [map_mul, map_mul, Prod.fst_mul, Prod.fst_mul, hg₀_prod.1]
    have h2 : D_v₀.evalAt v₀ (k₁ * (awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw)).1 * k₂) ∈
        divCongruence D_v₀ 𝒪₀ v₀ m := by
      simp only [map_mul, hg₀_prod.2, mul_one]; exact (divCongruence D_v₀ 𝒪₀ v₀ m).mul_mem hk₁p.2 hk₂p.2
    have h1' : ∃ k₁' ∈ indefAwaySubgroup iso, ∃ k₂' ∈ indefAwaySubgroup iso,
        (quatProductEquiv D_v₀ v₀
          (k₁ * (awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw)).1 * k₂)).1 =
          k₁' * awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw) * k₂' := ⟨_, hk₁p.1, _, hk₂p.1, h1⟩
    rw [show (if ∃ k₁' ∈ indefAwaySubgroup iso, ∃ k₂' ∈ indefAwaySubgroup iso,
          (quatProductEquiv D_v₀ v₀
            (k₁ * (awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw)).1 * k₂)).1 =
            k₁' * awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw) * k₂' then (1 : ℂ) else 0) = 1 from by
        simp only [h1', ↓reduceIte],
      show (if D_v₀.evalAt v₀ (k₁ * (awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw)).1 * k₂) ∈
          divCongruence D_v₀ 𝒪₀ v₀ m then (1 : ℂ) else 0) = 1 from by
        simp only [h2, ↓reduceIte],
      mul_one]
    dsimp only [K_indef] at hg ⊢
    simp only [hg, ↓reduceIte]
  · dsimp only [K_indef] at hg ⊢
    simp only [hg, ↓reduceIte]
    by_cases h1 : ∃ k₁ ∈ indefAwaySubgroup iso, ∃ k₂ ∈ indefAwaySubgroup iso,
        (quatProductEquiv D_v₀ v₀ g).1 = k₁ * awayDiagTAt D_v₀ v₀ w hw (φ_indef w hw) * k₂
    · have h2 : D_v₀.evalAt v₀ g ∉ divCongruence D_v₀ 𝒪₀ v₀ m := by
        intro hv₀; apply hg
        obtain ⟨k₁, hk₁, k₂, hk₂, h_eq⟩ := h1
        have hk₁v : D_v₀.evalAt v₀ k₁.1 = 1 := k₁.2
        have hk₂v : D_v₀.evalAt v₀ k₂.1 = 1 := k₂.2
        let u₂ : D_v₀.QuatAdelic := k₂.1 * D_v₀.singleQuatUnit v₀ (D_v₀.evalAt v₀ g)
        have hu₂ : u₂ ∈ K_indef := (hK u₂).mpr ⟨by
            have hp : (quatProductEquiv D_v₀ v₀ u₂).1 = k₂ := Subtype.ext <| by
              change u₂ * (D_v₀.singleQuatUnit v₀ (D_v₀.evalAt v₀ u₂))⁻¹ = k₂.1
              rw [show D_v₀.evalAt v₀ u₂ = D_v₀.evalAt v₀ g by
                simp [u₂, map_mul, hk₂v, evalAt_singleQuatUnit_eq']]
              dsimp only [u₂]; group
            exact hp ▸ hk₂,
          by simpa [u₂, map_mul, hk₂v, evalAt_singleQuatUnit_eq'] using hv₀⟩
        refine mem_doubleCoset.mpr ⟨k₁.1, (hK k₁.1).mpr ⟨by
            have hp : (quatProductEquiv D_v₀ v₀ k₁.1).1 = k₁ := Subtype.ext <| by
              change k₁.1 * (D_v₀.singleQuatUnit v₀ (D_v₀.evalAt v₀ k₁.1))⁻¹ = k₁.1
              rw [hk₁v, map_one, inv_one, mul_one]
            rw [hp]; exact hk₁, by rw [hk₁v]; exact (divCongruence D_v₀ 𝒪₀ v₀ m).one_mem⟩, u₂, hu₂, ?_⟩
        apply quatAdelic_ext_op; intro q
        by_cases hqv : q = v₀
        · rw [hqv]; simp only [map_mul, u₂, hk₁v, hk₂v, evalAt_singleQuatUnit_eq', one_mul]
          rw [hg₀_prod.2, one_mul]
        · have h_q := congrArg (fun x : quatAwaySubgroup D_v₀ v₀ ↦ D_v₀.evalAt q x.1) h_eq
          simpa [u₂, map_mul, evalAt_singleQuatUnit_ne'' D_v₀ hqv, g₀] using
            (evalAt_awayProd_ne_v₀ hqv g).symm.trans h_q
      simp only [h1, ↓reduceIte, h2, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

private lemma doubleCoset_tsum_eq_quatHeckeOp {D : QuatAlg F} (K : Subgroup D.QuatAdelic)
    (hopen : IsOpen (K : Set D.QuatAdelic)) (hcpt : IsCompact (K : Set D.QuatAdelic))
    (g₀ : D.QuatAdelic) {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {f : D.QuatAdelic → V}
    (hf : ∀ u ∈ K, ∀ x, f (x * u) = f x) (g : D.QuatAdelic) :
    (∑' q : D.QuatAdelic ⧸ K,
        (if q.out ∈ doubleCoset g₀ (K : Set _) K then (1 : ℂ) else 0) • f (g * q.out)) =
      quatHeckeOp g₀ K f g := by
  have _ := finite_decompQuotient_quat hopen hcpt g₀
  have _ : Fintype (DecompQuotient K K g₀) := Fintype.ofFinite _
  let ι : DecompQuotient K K g₀ → D.QuatAdelic ⧸ K :=
    fun w ↦ QuotientGroup.mk ((w.out : D.QuatAdelic) * g₀)
  let S : Finset (D.QuatAdelic ⧸ K) := Finset.univ.image ι
  have hS_zero (q : D.QuatAdelic ⧸ K) (hq : q ∉ S) :
      q.out ∉ doubleCoset g₀ (K : Set _) K := by
    intro hmem
    obtain ⟨k₁, hk₁, k₂, hk₂, h⟩ := mem_doubleCoset.mp hmem
    let w : DecompQuotient K K g₀ := QuotientGroup.mk ⟨k₁, hk₁⟩
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g₀ • K).subgroupOf K) ⟨k₁, hk₁⟩
    have hq_eq : ι w = q := by
      rw [← QuotientGroup.out_eq' q]; refine QuotientGroup.eq.mpr ?_
      have h_eq : (w.out : D.QuatAdelic) = k₁ * (n : D.QuatAdelic) := by
        simpa [w, Subgroup.coe_mul] using congrArg Subtype.val hn
      have hq_mem : ((w.out : D.QuatAdelic) * g₀)⁻¹ * q.out =
          (g₀⁻¹ * ((n⁻¹ : K) : D.QuatAdelic) * g₀) * k₂ := by
        rw [h, h_eq]; change _ = (g₀⁻¹ * (n : D.QuatAdelic)⁻¹ * g₀) * k₂; group
      rw [hq_mem]
      exact K.mul_mem (conj_mem_of_stabilizer g₀ n⁻¹) hk₂
    exact hq (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hq_eq⟩)
  rw [tsum_eq_sum (s := S) fun q hq ↦ by simp [hS_zero q hq],
    Finset.sum_image fun _ _ _ _ h ↦ mk_out_mul_injective K K g₀ h]
  simp only [quatHeckeOp, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply,
    quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hw_mem : (ι w).out ∈ doubleCoset g₀ (K : Set _) K := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K ((w.out : D.QuatAdelic) * g₀)
    have hu' : (ι w).out = (w.out : D.QuatAdelic) * g₀ * u := hu
    exact mem_doubleCoset.mpr ⟨w.out, w.out.2, u, u.2, hu'⟩
  dsimp only [ι] at hw_mem
  simp only [hw_mem, ↓reduceIte, one_smul]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K ((w.out : D.QuatAdelic) * g₀)
  have hu' : (ι w).out = (w.out : D.QuatAdelic) * g₀ * u := hu
  rw [hu', ← mul_assoc, hf u u.2]

lemma quatConvOp_awayHeckeT_eq_quatHeckeT (D_inf : QuatAlg F) (w' : QuatWeight F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (m : ℕ) (K' K₀ : Subgroup D_inf.QuatAdelic)
    (hK₀_open : IsOpen (K₀ : Set D_inf.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D_inf.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (w : New.FinPlace F) (hw : w ≠ v₀) {f : DefiniteQuatFn D_inf w'} (hf : f ∈ DefiniteQuatForms D_inf w' K₀) :
    quatConvOp D_inf w' K₀ (defTestFn D_inf v₀ (φ_inf v₀) (awayHeckeT D_inf v₀ φ_inf K₀ w hw)
        (grpInd (New.localCongruence (Fin 2) v₀ m))) f =
      quatHeckeT D_inf w (φ_inf w) K₀ f := by
  ext g idx
  rw [quatConvOp]
  simp_rw [defTestFn_awayHeckeT_eq_doubleCoset D_inf v₀ φ_inf m K' K₀ hK₀_le hK'_away hK₀_char
    hmax_v₀ w hw]
  exact congrFun (doubleCoset_tsum_eq_quatHeckeOp K₀ hK₀_open hK₀_cpt _ hf.2.2 g) idx

lemma indefConvOp_awayHeckeT_eq_indefQuatHeckeT [NumberField.IsTotallyReal F]
    {D_inf D_v₀ : QuatAlg F} {τ₀ : InfinitePlace F} {v₀ : New.FinPlace F} (w' : QuatWeight F)
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀) (𝒪₀ : D_v₀.QuatOrder) (m : ℕ)
    (hopen' : IsOpen (indefLevelSubgroup iso 𝒪₀ m : Set D_v₀.QuatAdelic))
    (hcpt' : IsCompact (indefLevelSubgroup iso 𝒪₀ m : Set D_v₀.QuatAdelic))
    (hsplit₀ : D_v₀.IsSplitAtInfPlace τ₀)
    (w : New.FinPlace F) (hw : w ≠ v₀) (hwS : w ∉ S)
    {f : IndefQuatFn D_v₀ τ₀ w'} (hf : f ∈ IndefQuatForms D_v₀ τ₀ hsplit₀ w' (indefLevelSubgroup iso 𝒪₀ m)) :
    indefConvOp D_v₀ τ₀ w' (indefLevelSubgroup iso 𝒪₀ m)
        (indefTestFn iso (awayHeckeT D_inf v₀ φ_inf K₀ w hw) (grpInd (divCongruence D_v₀ 𝒪₀ v₀ m))) f =
      indefQuatHeckeT D_v₀ w (φ_indef w hw) (indefLevelSubgroup iso 𝒪₀ m) f := by
  ext z g idx
  rw [indefConvOp]
  simp_rw [indefTestFn_awayHeckeT_eq_doubleCoset iso 𝒪₀ m hw hwS]
  exact congrFun (doubleCoset_tsum_eq_quatHeckeOp (indefLevelSubgroup iso 𝒪₀ m) hopen' hcpt' _
    (fun u hu x ↦ hf.2.1 u hu z x) g) idx

private lemma right_ind_tsum_eq_quatRightTranslate {D : QuatAlg F} (K : Subgroup D.QuatAdelic)
    (s : D.QuatAdelic) {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {f : D.QuatAdelic → V}
    (hf : ∀ u ∈ K, ∀ x, f (x * u) = f x) (g : D.QuatAdelic) :
    (∑' q : D.QuatAdelic ⧸ K, (if s⁻¹ * q.out ∈ K then (1 : ℂ) else 0) • f (g * q.out)) =
      quatRightTranslate s f g := by
  rw [tsum_eq_single (QuotientGroup.mk s) fun q hq ↦ by
    have hnot : s⁻¹ * q.out ∉ K := fun h ↦ hq <|
      (QuotientGroup.out_eq' q).symm.trans (QuotientGroup.eq.mpr h).symm
    simp [hnot]]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K s
  have hu' : (QuotientGroup.mk (s := K) s).out = s * u := hu
  simp only [hu', show s⁻¹ * (s * u) = u by group, u.2, ↓reduceIte, one_smul, ← mul_assoc,
    hf u u.2, quatRightTranslate, LinearMap.coe_mk, AddHom.coe_mk]

lemma quatConvOp_awayHeckeS_eq_rightTranslate (D_inf : QuatAlg F) (w' : QuatWeight F) (v₀ : New.FinPlace F)
    (φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
    (m : ℕ) (K' K₀ : Subgroup D_inf.QuatAdelic)
    (hK₀_le : K₀ ≤ K') (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (w : New.FinPlace F) (hw : w ≠ v₀) {f : DefiniteQuatFn D_inf w'} (hf : f ∈ DefiniteQuatForms D_inf w' K₀) :
    quatConvOp D_inf w' K₀ (defTestFn D_inf v₀ (φ_inf v₀) (awayHeckeS D_inf v₀ φ_inf K₀ w hw)
        (grpInd (New.localCongruence (Fin 2) v₀ m))) f =
      quatRightTranslate (awayDiagS D_inf v₀ φ_inf w hw).1 f := by
  let s := awayDiagS D_inf v₀ φ_inf w hw
  have hsv : D_inf.evalAt v₀ s.1 = 1 := s.2
  ext g idx
  have hfn (x : D_inf.QuatAdelic) :
      defTestFn D_inf v₀ (φ_inf v₀) (awayHeckeS D_inf v₀ φ_inf K₀ w hw)
        (grpInd (New.localCongruence (Fin 2) v₀ m)) x = if s.1⁻¹ * x ∈ K₀ then 1 else 0 := by
    have hK₀ := mem_K₀_iff_product D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀ (s.1⁻¹ * x)
    have hprod : (quatProductEquiv D_inf v₀ (s.1⁻¹ * x)).1 = s⁻¹ * (quatProductEquiv D_inf v₀ x).1 :=
      Subtype.ext <| by
        change (s.1⁻¹ * x) * (D_inf.singleQuatUnit v₀ (D_inf.evalAt v₀ (s.1⁻¹ * x)))⁻¹ =
          s.1⁻¹ * (x * (D_inf.singleQuatUnit v₀ (D_inf.evalAt v₀ x))⁻¹)
        rw [map_mul, map_inv, hsv, inv_one, one_mul]; group
    have hv₀' : ((quatProductEquiv D_inf v₀ (s.1⁻¹ * x)).2 ∈ H_v₀_GL2 D_inf v₀ (φ_inf v₀) m) ↔
        Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ x) ∈ New.localCongruence (Fin 2) v₀ m := by
      change Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ (s.1⁻¹ * x)) ∈
          New.localCongruence (Fin 2) v₀ m ↔
        Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ x) ∈ New.localCongruence (Fin 2) v₀ m
      rw [map_mul, map_inv, hsv, inv_one, one_mul]
    change (if s⁻¹ * (quatProductEquiv D_inf v₀ x).1 ∈ K_away_inf D_inf v₀ K₀ then (1 : ℂ) else 0) *
        (if Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ x) ∈ New.localCongruence (Fin 2) v₀ m then 1 else 0) =
      if s.1⁻¹ * x ∈ K₀ then 1 else 0
    by_cases h1 : s⁻¹ * (quatProductEquiv D_inf v₀ x).1 ∈ K_away_inf D_inf v₀ K₀ <;>
      by_cases h2 : Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ x) ∈ New.localCongruence (Fin 2) v₀ m
    · have hk : s.1⁻¹ * x ∈ K₀ := hK₀.mpr ⟨hprod ▸ h1, hv₀'.mpr h2⟩
      simp only [h1, h2, hk, ↓reduceIte, mul_one]
    · have hk : s.1⁻¹ * x ∉ K₀ := fun hm ↦ h2 (hv₀'.mp (hK₀.mp hm).2)
      simp only [h1, h2, hk, ↓reduceIte, mul_zero]
    · have hk : s.1⁻¹ * x ∉ K₀ := fun hm ↦ h1 (hprod ▸ (hK₀.mp hm).1)
      simp only [h1, h2, hk, ↓reduceIte, zero_mul]
    · have hk : s.1⁻¹ * x ∉ K₀ := fun hm ↦ h1 (hprod ▸ (hK₀.mp hm).1)
      simp only [h1, h2, hk, ↓reduceIte, zero_mul]
  rw [quatConvOp]; simp_rw [hfn]
  exact congrFun (right_ind_tsum_eq_quatRightTranslate K₀ s.1 hf.2.2 g) idx

lemma indefConvOp_awayHeckeS_eq_rightTranslate [NumberField.IsTotallyReal F]
    {D_inf D_v₀ : QuatAlg F} {τ₀ : InfinitePlace F} {v₀ : New.FinPlace F} (w' : QuatWeight F)
    {φ_inf : ∀ w : New.FinPlace F,
      D_inf.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
      D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w)}
    {S : Finset (New.FinPlace F)} {K₀ : Subgroup D_inf.QuatAdelic}
    (iso : AwayConjIso D_inf D_v₀ v₀ φ_inf φ_indef S K₀) (𝒪₀ : D_v₀.QuatOrder) (m : ℕ)
    (hsplit₀ : D_v₀.IsSplitAtInfPlace τ₀)
    (w : New.FinPlace F) (hw : w ≠ v₀) (hwS : w ∉ S)
    {f : IndefQuatFn D_v₀ τ₀ w'} (hf : f ∈ IndefQuatForms D_v₀ τ₀ hsplit₀ w' (indefLevelSubgroup iso 𝒪₀ m)) :
    indefConvOp D_v₀ τ₀ w' (indefLevelSubgroup iso 𝒪₀ m)
        (indefTestFn iso (awayHeckeS D_inf v₀ φ_inf K₀ w hw) (grpInd (divCongruence D_v₀ 𝒪₀ v₀ m))) f =
      indefRightTranslate D_v₀ τ₀ w' (awayDiagSAt D_v₀ v₀ w hw (φ_indef w hw)).1 f := by
  let s := awayDiagSAt D_v₀ v₀ w hw (φ_indef w hw)
  have hsv : D_v₀.evalAt v₀ s.1 = 1 := s.2
  ext z g idx
  have hfn (x : D_v₀.QuatAdelic) :
      indefTestFn iso (awayHeckeS D_inf v₀ φ_inf K₀ w hw) (grpInd (divCongruence D_v₀ 𝒪₀ v₀ m)) x =
        if s.1⁻¹ * x ∈ indefLevelSubgroup iso 𝒪₀ m then 1 else 0 := by
    dsimp only [indefTestFn, grpProdFn]; rw [iso_awayHeckeS_eq iso 𝒪₀ m hw hwS]
    dsimp only [awayHeckeSAt, grpInd]; rw [K_away_inf_indefLevel iso 𝒪₀ m]
    have hprod : (quatProductEquiv D_v₀ v₀ (s.1⁻¹ * x)).1 = s⁻¹ * (quatProductEquiv D_v₀ v₀ x).1 :=
      Subtype.ext <| by
        change (s.1⁻¹ * x) * (D_v₀.singleQuatUnit v₀ (D_v₀.evalAt v₀ (s.1⁻¹ * x)))⁻¹ =
          s.1⁻¹ * (x * (D_v₀.singleQuatUnit v₀ (D_v₀.evalAt v₀ x))⁻¹)
        rw [map_mul, map_inv, hsv, inv_one, one_mul]; group
    have hv₀ : D_v₀.evalAt v₀ (s.1⁻¹ * x) = D_v₀.evalAt v₀ x := by simp [map_mul, map_inv, hsv]
    have hiff : s.1⁻¹ * x ∈ indefLevelSubgroup iso 𝒪₀ m ↔
        s⁻¹ * (quatProductEquiv D_v₀ v₀ x).1 ∈ indefAwaySubgroup iso ∧
          D_v₀.evalAt v₀ x ∈ divCongruence D_v₀ 𝒪₀ v₀ m := by
      change (quatProductEquiv D_v₀ v₀ (s.1⁻¹ * x)).1 ∈ indefAwaySubgroup iso ∧
          D_v₀.evalAt v₀ (s.1⁻¹ * x) ∈ divCongruence D_v₀ 𝒪₀ v₀ m ↔ _
      rw [hprod, hv₀]
    rw [hiff]
    by_cases h1 : s⁻¹ * (quatProductEquiv D_v₀ v₀ x).1 ∈ indefAwaySubgroup iso <;>
      by_cases h2 : D_v₀.evalAt v₀ x ∈ divCongruence D_v₀ 𝒪₀ v₀ m <;>
      simp [s, h1, h2]
  rw [indefConvOp]; simp_rw [hfn]
  exact congrFun (right_ind_tsum_eq_quatRightTranslate (indefLevelSubgroup iso 𝒪₀ m) s.1
    (fun u hu x ↦ hf.2.1 u hu z x) g) idx

lemma awayIntAt_grpConv {D : QuatAlg F} {v₀ q : New.FinPlace F}
    {φ : ∀ v : New.FinPlace F, D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)}
    {K : Subgroup (quatAwaySubgroup D v₀)} {ψ₁ ψ₂ : quatAwaySubgroup D v₀ → ℂ}
    (h₁ : ∀ x, ψ₁ x ≠ 0 → AwayIntAt D v₀ φ q x) (h₂ : ∀ x, ψ₂ x ≠ 0 → AwayIntAt D v₀ φ q x)
    (x : quatAwaySubgroup D v₀) (hx : grpConv K ψ₁ ψ₂ x ≠ 0) : AwayIntAt D v₀ φ q x := by
  obtain ⟨r, hr⟩ : ∃ r : quatAwaySubgroup D v₀ ⧸ K, ψ₁ r.out * ψ₂ (r.out⁻¹ * x) ≠ 0 := by
    by_contra h; push Not at h; exact hx (by simp [grpConv, h])
  obtain ⟨hr1, hr2⟩ := mul_ne_zero_iff.mp hr
  have hm := (New.localIntGL (Fin 2) q).mul_mem (h₁ r.out hr1) (h₂ (r.out⁻¹ * x) hr2)
  simpa [AwayIntAt, map_mul] using hm

lemma awayIntAt_awayHeckeT {D : QuatAlg F} {v₀ q w : New.FinPlace F}
    {φ : ∀ v : New.FinPlace F, D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)}
    {K₀ : Subgroup D.QuatAdelic} (hmax_q : IsMaximalCompactAt D K₀ q (φ q))
    (hqw : w ≠ q) (hw : w ≠ v₀) (x : quatAwaySubgroup D v₀)
    (hx : awayHeckeT D v₀ φ K₀ w hw x ≠ 0) : AwayIntAt D v₀ φ q x := by
  have hmem : ∃ k₁ ∈ K_away_inf D v₀ K₀, ∃ k₂ ∈ K_away_inf D v₀ K₀,
      x = k₁ * awayDiagT D v₀ φ w hw * k₂ := by
    by_contra hn
    exact hx (by dsimp only [awayHeckeT, awayHeckeTAt, awayDiagT]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hn)
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := hmem
  have hk (k : quatAwaySubgroup D v₀) (hk_mem : k ∈ K_away_inf D v₀ K₀) : AwayIntAt D v₀ φ q k := by
    obtain ⟨M, hM⟩ := hmax_q.2 k.1 hk_mem
    rw [AwayIntAt, ← hM]
    exact New.mem_intGL.mpr ⟨fun i j ↦ (M.1 i j).property, fun i j ↦ (M.inv i j).property⟩
  have hd : AwayIntAt D v₀ φ q (awayDiagT D v₀ φ w hw) := by
    change Units.map (φ q).toMonoidHom (D.evalAt q (D.singleQuatUnit w _)) ∈ _
    rw [evalAt_singleQuatUnit_ne'' D hqw.symm, map_one]; exact (New.localIntGL (Fin 2) q).one_mem
  simpa [AwayIntAt, map_mul] using
    (New.localIntGL (Fin 2) q).mul_mem ((New.localIntGL (Fin 2) q).mul_mem (hk k₁ hk₁) hd) (hk k₂ hk₂)

lemma awayIntAt_awayHeckeS {D : QuatAlg F} {v₀ q w : New.FinPlace F}
    {φ : ∀ v : New.FinPlace F, D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)}
    {K₀ : Subgroup D.QuatAdelic} (hmax_q : IsMaximalCompactAt D K₀ q (φ q))
    (hqw : w ≠ q) (hw : w ≠ v₀) (x : quatAwaySubgroup D v₀)
    (hx : awayHeckeS D v₀ φ K₀ w hw x ≠ 0) : AwayIntAt D v₀ φ q x := by
  have hmem : (awayDiagS D v₀ φ w hw)⁻¹ * x ∈ K_away_inf D v₀ K₀ := by
    by_contra hn
    exact hx (by dsimp only [awayHeckeS, awayHeckeSAt, awayDiagS]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hn)
  obtain ⟨M, hM⟩ := hmax_q.2 _ hmem
  have hm : Units.map (φ q).toMonoidHom (D.evalAt q ((awayDiagS D v₀ φ w hw)⁻¹ * x).1) ∈
      New.localIntGL (Fin 2) q := by
    change Units.map (φ q).toMonoidHom
      (D.evalAt q ((quatAwaySubgroup D v₀).subtype ((awayDiagS D v₀ φ w hw)⁻¹ * x))) ∈ _
    rw [← hM]
    exact New.mem_intGL.mpr ⟨fun i j ↦ (M.1 i j).property, fun i j ↦ (M.inv i j).property⟩
  have hd : D.evalAt q (awayDiagS D v₀ φ w hw).1 = 1 := by
    change D.evalAt q (D.singleQuatUnit w _) = 1; rw [evalAt_singleQuatUnit_ne'' D hqw.symm]
  simpa [AwayIntAt, map_mul, map_inv, hd] using hm

end Lib.HilbertGalois.SJL
