module

public import Lib.HilbertGalois.Carayol.CarayolAnalyticTheta
public import Lib.HilbertGalois.Carayol.CarayolGoodLocalization
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.HilbertGalois.Carayol.CarayolTangentArtinian
import Lib.HilbertGalois.Carayol.CarayolTangentBaseChange
import Lib.HilbertGalois.Carayol.CarayolTangentGoodArith
import Lib.HilbertGalois.Carayol.CarayolTangentRankOne
import Lib.HilbertGalois.Carayol.CarayolTangentS1Rank
import Lib.HilbertGalois.Carayol.CarayolTangentSep
import Lib.HilbertGalois.Carayol.CarayolTangentStep2
import Lib.HilbertGalois.Carayol.CarayolTangentTrans

/-!
# Morita `d = 1` first-order tangent bound `Module.finrank k T ≤ 1`

Assembles the tangent-bound pipeline (`CarayolTangentBaseChange`, `CarayolTangentGoodArith`,
`CarayolTangentStep2`, `CarayolTangentS1Rank`, `CarayolTangentTorsionAlg`, `CarayolTangentTrans`,
`CarayolTangentArtinian`, `CarayolTangentDeformMap`, `CarayolTangentPowBound`,
`CarayolTangentSepAux`, `CarayolTangentSep`) to establish
`Module.finrank (ResidueField v.valuationSubring) T ≤ 1`.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

theorem carayol_arc_finrank_tangent_le_one {D : QuatAlg F} {τ₀ : InfinitePlace F} {𝒪 : D.QuatOrder}
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ} (hr3 : 3 ≤ r)
    {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w}
    (h𝒪_max : ∀ u : New.FinPlace F, u ∉ S_bad → D.IsSplitAtFinPlace u →
      ∃ φ : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u),
        ∀ x : D.atFinPlace u, x ∈ D.localOrder 𝒪 u ↔
          ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt u),
            M.map (algebraMap (New.LocInt u) (New.LocField u)) = φ x)
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))}
    [AlgebraicGeometry.IsReduced M.left]
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH M.left
      (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))))
    {ι : Type} [Finite ι] {η_i : ι → (Spec (CommRingCat.of ℂ) ⟶ M.left)}
    (hη_dense : New.IsDenseFamily η_i)
    (hη_over_i : ∀ i, η_i i ≫ M.hom = Spec.map (CommRingCat.ofHom
      ((cmEmbAt F d τ₀).comp (carayolGoodLocRing D d S_bad r N_T hw).val)))
    (z_i : ι → UpperHalfPlane)
    {L_i : ι → Submodule ℤ (carayolTangentSpace F)} [∀ i, New.IsFullRankLattice (L_i i)]
    (e_i : ∀ i, carayolTangentSpace F →+ (Over.mk (η_i i) ⟶ X.total))
    (he_ker_i : ∀ i u, e_i i u = 0 ↔ u ∈ L_i i)
    (he_smul_i : ∀ i c u, c • e_i i u = e_i i (carayolCMActionFun τ₀ (fun _ ↦ -1) d (z_i i) c u))
    (he_hol_i : ∀ i, New.HolomorphicAt (fun w ↦ (e_i i w).left) 0)
    {v : Valuation ℂ NNReal} {α : Spec (CommRingCat.of v.valuationSubring) ⟶ M.left}
    {ηn : Spec (CommRingCat.of ℂ) ⟶ M.left} (hα : New.specMap v.valuationSubring.subtype ≫ α = ηn)
    (hη_over : ηn ≫ M.hom = Spec.map (CommRingCat.ofHom
      ((cmEmbAt F d τ₀).comp (carayolGoodLocRing D d S_bad r N_T hw).val)))
    (hmax : (M.hom (α (closedPoint v.valuationSubring))).asIdeal.IsMaximal)
    (hcard : Nat.card H = N_T) (hlev_kill : ∃ i_lev : ℕ, ∀ l : Lev, (r ^ i_lev * N_T) • l = 0)
    (z : UpperHalfPlane) {L : Submodule ℤ (carayolTangentSpace F)} [New.IsFullRankLattice L]
    (e_η : carayolTangentSpace F →+ (Over.mk ηn ⟶ X.total))
    (he_ker : ∀ u, e_η u = 0 ↔ u ∈ L)
    (_he_fib : New.IsSeparatingFamily fun u : carayolTangentSpace F ↦ (lift (e_η u) (𝟙 (Over.mk ηn))).left)
    (he_smul : ∀ c u, c • e_η u = e_η (carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u))
    (_he_quat : ∀ q u, e_η u ≫ X.quatAct q =
      e_η (carayolQuatActionFun d e₀ z (quatMap (algebraMap F (cmCompositum F d)) q.val) u))
    (he_hol_η : New.HolomorphicAt (fun w ↦ (e_η w).left) 0)
    (hrig : CarayolHasSpanningCoords (X := X) (New.specMap (residue v.valuationSubring) ≫ α))
    (T : ModuleCat (ResidueField v.valuationSubring))
    (τ : Spec (CommRingCat.of (TrivSqZeroExt (ResidueField v.valuationSubring)
      (Module.Dual (ResidueField v.valuationSubring) T))) ⟶ M.left)
    (hred : New.Variety.sqZeroReduction (ResidueField v.valuationSubring)
      (Module.Dual (ResidueField v.valuationSubring) T) ≫ τ =
        New.specMap (residue v.valuationSubring) ≫ α)
    (hover : τ ≫ M.hom =
      New.specMap (algebraMap (ResidueField v.valuationSubring)
        (TrivSqZeroExt (ResidueField v.valuationSubring)
          (Module.Dual (ResidueField v.valuationSubring) T))) ≫
        (New.specMap (residue v.valuationSubring) ≫ α) ≫ M.hom)
    (hinj : ∀ l : T,
      New.specMap (TrivSqZeroExt.map (Module.Dual.eval (ResidueField v.valuationSubring) T l)).toRingHom ≫ τ =
        New.specMap (algebraMap (ResidueField v.valuationSubring)
          (TrivSqZeroExt (ResidueField v.valuationSubring) (ResidueField v.valuationSubring))) ≫
          (New.specMap (residue v.valuationSubring) ≫ α) →
      l = 0) :
    Module.finrank (ResidueField v.valuationSubring) T ≤ 1 := by
  by_contra h_gt
  let k₀ := IsLocalRing.ResidueField v.valuationSubring
  let k := AlgebraicClosure k₀
  let ι_k : k₀ →+* k := algebraMap k₀ k
  let x₀ : CarayolThetaObject X (Spec (CommRingCat.of k₀)) :=
    New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α
  let x₀_k : CarayolThetaObject X (Spec (CommRingCat.of k)) := New.specMap ι_k ≫ x₀
  obtain ⟨τ_k, hred_k, hover_k, hinj_k⟩ := carayol_baseChange_fin2_algCl h_gt τ hred hover hinj
  obtain ⟨wE, p, hp_prime, U, b, c, e_w, levInt, _hwE_good, hchar_k₀, hker_ρ₀, hb_ρ₀, hcop,
    hc_mem, hc_ne, hew_sub, hew_dvd, hlev_kill', hlev_cop, hcard_unit, hstar_unit⟩ :=
    carayol_goodPlace_arith hr3 h𝒪_max hα hη_over hmax hcard hlev_kill
  let E := cmCompositum F d
  let β := carayolHalfInt F d
  let R := carayolGoodLocRing D d S_bad r N_T hw
  let ρ_X : 𝓞 E →+* R := algebraMap (𝓞 E) R
  let ρ₀ : 𝓞 E →+* k₀ := (Spec.preimage (x₀ ≫ M.hom)).hom.comp ρ_X
  let ρ₀_k : 𝓞 E →+* k := ι_k.comp ρ₀
  have hchar_k : ringChar k = p := by
    rw [ringChar.eq_iff]
    constructor; intro n
    have h1 : (n : k) = ι_k (n : k₀) := (map_natCast ι_k n).symm
    rw [h1, map_eq_zero_iff ι_k ι_k.injective]
    exact CharP.cast_eq_zero_iff k₀ p n
  let : Fact (ringChar k).Prime := ⟨hchar_k ▸ hp_prime.out⟩
  have hρ₀_comp : (Spec.preimage (x₀ ≫ M.hom ≫ New.specMap ρ_X)).hom = ρ₀ := by
    rw [← Category.assoc, Spec.preimage_comp, CommRingCat.hom_comp, Spec.preimage_map]; rfl
  have hker_ρk : RingHom.ker ρ₀_k = wE.asIdeal := by
    rw [← hker_ρ₀, hρ₀_comp]; ext a
    simp only [ρ₀_k, RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff ι_k ι_k.injective]
  have hb_ρk : ρ₀_k (β - b) = 0 := by
    rw [hρ₀_comp] at hb_ρ₀
    change ι_k (ρ₀ (β - b)) = 0
    rw [hb_ρ₀, map_zero]
  have hcard_unit_k : IsUnit (Nat.card H : k) := by simpa using hcard_unit.map ι_k
  have hrig_k : CarayolHasSpanningCoords (X := X) x₀_k := carayol_hasSpanningCoords_comp ι_k hrig
  have hx₀k_base_ring : (Spec.preimage (x₀_k ≫ (M.hom ≫ New.specMap ρ_X))).hom = ρ₀_k := by
    ext a
    dsimp only [x₀_k]
    rw [Category.assoc, Spec.preimage_comp, CommRingCat.hom_comp, RingHom.comp_apply,
      Spec.preimage_map]
    change ι_k ((Spec.preimage (x₀ ≫ M.hom ≫ New.specMap ρ_X)).hom a) = ι_k (ρ₀ a)
    rw [hρ₀_comp]
  obtain ⟨st2⟩ := carayol_step2_rank_one_setup X hη_dense hη_over_i z_i e_i he_ker_i he_smul_i
    he_hol_i hα hη_over z e_η he_ker he_smul he_hol_η wE U b hstar_unit ι_k x₀_k rfl
    ρ₀_k hx₀k_base_ring hker_ρk hb_ρk τ_k hred_k hover_k
  let V_val := v.valuationSubring
  let x_V : CarayolThetaObject X (Spec (CommRingCat.of V_val)) := α
  have hquat_V := carayol_pullback_quatAct_laws X x_V
  have _ : New.IsIsogeny (c • 𝟙 x_V.groupScheme) := carayol_isIsogeny_smul_id x_V hc_ne
  obtain ⟨S₁, _, _, hS₁_fin, hS₁_flat, ι₁, hι₁_mono, _hι₁_closed, hι₁_univ⟩ :=
    carayol_morita_torsion_direct_summand (A := x_V.groupScheme) U rfl
      (carayolPullbackQuatAct X x_V) hquat_V.1 hquat_V.2.1 hquat_V.2.2.1
      hquat_V.2.2.2.1 hquat_V.2.2.2.2.1 hc_mem hc_ne hew_sub hew_dvd
  have _ : Module.Free V_val S₁ := Module.free_of_flat_of_isLocalRing
  have hfin_S1 : Module.finrank V_val S₁ = Nat.card (𝓞 E ⧸ wE.asIdeal) ^ 2 :=
    carayol_finrank_S1_eq τ₀ X hα z e_η he_ker he_smul he_hol_η wE U hc_mem hc_ne
      b k x₀_k ρ₀_k τ_k st2 hι₁_mono hι₁_univ
  let res_Vk : V_val →+* k := ι_k.comp (IsLocalRing.residue V_val)
  let : Algebra V_val k := res_Vk.toAlgebra
  have hx_Vk : New.specMap (algebraMap V_val k) ≫ x_V = x₀_k := by
    change New.specMap (ι_k.comp (IsLocalRing.residue V_val)) ≫ α =
      New.specMap ι_k ≫ New.specMap (IsLocalRing.residue V_val) ≫ α
    rw [New.specMap, New.specMap, New.specMap, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  let S₁_k := TensorProduct V_val k S₁
  have hfin_S1_k : Module.finrank k S₁_k = Nat.card (𝓞 E ⧸ wE.asIdeal) ^ 2 :=
    (carayol_finrank_baseChange (V := V_val) (k := k) (S₁ := S₁)).trans hfin_S1
  have hS₁_k_fin : Module.Finite k S₁_k :=
    Module.finite_of_finrank_pos (by rw [hfin_S1_k]; exact pow_pos Nat.card_pos 2)
  let e_S1 := carayolTorsionAlgEquiv (X := X) (k := k) (x₀_k := x₀_k) (wE := wE) (U := U)
    hx_Vk hι₁_mono hι₁_univ
  have he_nat : CarayolTorsionNat X x₀_k wE U e_S1 := fun ψ φ ↦
    carayolTorsionAlgEquiv_naturality X x₀_k wE U hx_Vk hι₁_mono hι₁_univ ψ φ
  have _ : Finite (CarayolTorsionFun X x₀_k wE U k) :=
    carayolTorsionFun_finite X x₀_k wE U (e_S1 k)
  let o₀ := carayolTorsionOrigin X x₀_k wE U e_S1
  let tr := carayolTorsionTrans X x₀_k wE U e_S1 he_nat
  have htr : ∀ t : S₁_k →ₐ[k] k, o₀.comp (tr t).toAlgHom = t :=
    carayolTorsionOrigin_comp_trans X x₀_k wE U e_S1 he_nat
  obtain ⟨hy_L_fst, hy_L_ne⟩ := carayol_torsionYL_props X x₀_k wE U e_S1 he_nat
    st2.hy_L_inf st2.hy_L_wE st2.hy_L_q11 st2.hy_L_ne0
  have htan_le := carayol_torsionAlg_tangent_le_one st2 hker_ρk hb_ρk hcop e_S1 he_nat
  obtain ⟨B, _, _, hB_local, q_B, e_lift, s_B, τ_B, N, hN_eq, hτ_fst, hτ_snd, hτ_pow, hτ_dvd,
    hs_comp⟩ := carayol_artinian_local_factor o₀ tr htr
      ((e_S1 (TrivSqZeroExt k k)).symm ⟨st2.y_L_pt, st2.hy_L_wE, st2.hy_L_q11⟩)
      hy_L_fst hy_L_ne htan_le
  let e_sub (C : Type) [CommRing C] [Algebra k C] :
      CarayolTorsionFun X x₀_k wE U C ≃ carayolT₁Submodule X wE U k x₀_k C :=
    { toFun := fun y ↦ ⟨y.1, y.2⟩
      invFun := fun y ↦ ⟨y.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let h_e_S1 (C : Type) [CommRing C] [Algebra k C] :
      (S₁_k →ₐ[k] C) ≃ carayolT₁Submodule X wE U k x₀_k C :=
    (e_S1 C).trans (e_sub C)
  have hN_eq' : Nat.card (𝓞 E ⧸ RingHom.ker ρ₀_k) ^ 2 =
      N * Nat.card (carayolT₁Submodule X wE U k x₀_k k) := by
    rw [hker_ρk, ← hfin_S1_k, hN_eq, Nat.card_congr (h_e_S1 k)]
  have hctx : CarayolStep5Ctx τ₀ X ηn z wE U b k x₀_k ρ₀_k τ_k :=
    { st2 := st2
      hred_k := hred_k
      hover_k := hover_k
      hinj_k := hinj_k
      hx₀k_base_ring := hx₀k_base_ring
      hker_ρk := hker_ρk
      hb_ρk := hb_ρk
      hcop := hcop
      c := c
      hc_mem := hc_mem
      hc_ne := hc_ne
      e_w := e_w
      hew_sub := hew_sub
      hew_dvd := hew_dvd
      hrig_k := hrig_k
      hcard_unit_k := hcard_unit_k
      levInt := levInt
      hlev_kill := hlev_kill'
      hlev_cop := by simpa [hchar_k, hker_ρk] using hlev_cop
      S₁_k := S₁_k
      hS₁_fin := hS₁_k_fin
      h_e_S1 := h_e_S1
      e_S1_nat := fun ψ φ ↦ he_nat ψ φ
      o₀ := o₀
      ho₀ := congrArg Subtype.val ((e_S1 k).apply_symm_apply 0)
      B := B
      q_B := q_B
      e_lift := e_lift
      s_B := s_B
      τ_B := τ_B
      N := N
      hN_eq := hN_eq'
      hτ_fst := hτ_fst
      hτ_snd := hτ_snd
      hτ_pow := hτ_pow
      hτ_dvd := hτ_dvd
      hs_comp := hs_comp
      hy_L_fst := hy_L_fst }
  exact hctx.step5_false

end Lib.HilbertGalois.Carayol
