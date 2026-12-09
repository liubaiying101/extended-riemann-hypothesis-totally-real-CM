module

public import Lib.HilbertGalois.BaseChange.LocalTameHeckeSum
import Lib.HilbertGalois.BaseChange.LocalTameLevelCosets
import Lib.HilbertGalois.BaseChange.QuatClassFieldLocal
import Lib.HilbertGalois.BaseChange.QuatOrderStabilizationAux

/-!
# Auxiliary lemmas for `v₀`-regularized level and order setup
-/

@[expose] public section

noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section V0OrderLevelSetupAux

lemma comap_below_eq_v0 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (σ : L ≃ₐ[F] L) (w : New.FinPlace L) :
    (w.comap σ.toRingHom).below F = w.below F := by
  ext a
  simp only [New.FinPlace.below, New.FinPlace.mem_comap]
  have h : RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom (algebraMap F L) a) =
      RingOfIntegers.mapRingHom (algebraMap F L) a := by ext; simp [σ.commutes]
  rw [h]

lemma locPrincipalCong_le_locK1_v0 {F : Type} [Field F] [NumberField F]
    (w : New.FinPlace F) (r : ℕ) : locPrincipalCong w r ≤ locK1 w r := by
  rintro g ⟨M, rfl, hM⟩
  exact ⟨⟨M, rfl, by simpa using hM 1 0⟩, by simpa using hM 1 1⟩

lemma locK1_le_locMaxCompact_v0 {F : Type} [Field F] [NumberField F]
    (w : New.FinPlace F) (r : ℕ) : locK1 w r ≤ locMaxCompact w := fun _ hg ↦
  locGamma0_le_locMaxCompact w r hg.1

lemma localOrder_mem_of_singleQuatUnit_mem_v0 {F : Type} [Field F] [NumberField F]
    (D : QuatAlg F) (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic) (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    (u : New.FinPlace F)
    (φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    {g : GL (Fin 2) (New.LocField u)}
    (hg : D.singleQuatUnit u (Units.map φ_u.symm.toMonoidHom g) ∈ K) :
    φ_u.symm g.val ∈ D.localOrder 𝒪 u := by
  have h1 := (hK_le hg u).1
  have hev : (D.evalAt u (D.singleQuatUnit u (Units.map φ_u.symm.toMonoidHom g))).val =
      φ_u.symm g.val := by
    have h2 := congrArg (fun m : GL (Fin 2) (New.LocField u) ↦ φ_u.symm m.val)
      (evalAt_quatLocEmb (D := D) (u := u) (φ_u := φ_u) g)
    simpa [quatLocEmb] using h2
  rwa [hev] at h1

lemma isMaximalCompactAt_of_isLocalLevelAt_v0 {F : Type} [Field F] [NumberField F]
    {D : QuatAlg F} {K : Subgroup D.QuatAdelic} {u : New.FinPlace F}
    {φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    (hlev : IsLocalLevelAt D K u φ_u (locMaxCompact u)) : IsMaximalCompactAt D K u φ_u :=
  ⟨fun M ↦ hlev.1 _ ⟨M, rfl⟩, fun k hk ↦ hlev.2 k hk⟩

def restrictedSubgroup_v0 {F : Type} [Field F] [NumberField F]
    (D : QuatAlg F) (𝒪 : D.QuatOrder)
    (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (L_loc : ∀ u : New.FinPlace F, Subgroup (GL (Fin 2) (New.LocField u))) :
    Subgroup D.QuatAdelic where
  carrier := {g | g ∈ D.adelicOrderUnits 𝒪 ∧
    ∀ u : New.FinPlace F, Units.map (φ u).toMonoidHom (D.evalAt u g) ∈ L_loc u}
  one_mem' := ⟨one_mem _, fun _ ↦ by simp⟩
  mul_mem' {_ _} ha hb := ⟨mul_mem ha.1 hb.1, fun u ↦ by
    simpa only [map_mul] using mul_mem (ha.2 u) (hb.2 u)⟩
  inv_mem' {_} ha := ⟨inv_mem ha.1, fun u ↦ by
    simpa only [map_inv] using inv_mem (ha.2 u)⟩

lemma locK1_map_locMap_iff {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u) (hram : w.asIdeal.ramificationIdx (𝓞 F) = 1) (r : ℕ)
    (g : GL (Fin 2) (New.LocField u)) :
    g ∈ locK1 u r ↔ Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) hw) g ∈ locK1 w r := by
  set f := New.locMap (algebraMap F L) hw
  have hv_eq (z : New.LocField u) : Valued.v (f z) = Valued.v z :=
    v_locMap_eq_of_ramificationIdx_eq_one hw hram z
  have h11 : Valued.v ((Matrix.GeneralLinearGroup.map f g : Matrix (Fin 2) (Fin 2) (New.LocField w)) 1 1 - 1) =
      Valued.v ((g : Matrix (Fin 2) (Fin 2) (New.LocField u)) 1 1 - 1) := by
    have h_eq : (Matrix.GeneralLinearGroup.map f g : Matrix (Fin 2) (Fin 2) (New.LocField w)) 1 1 - 1 =
        f ((g : Matrix (Fin 2) (Fin 2) (New.LocField u)) 1 1 - 1) := by simp [map_sub]
    rw [h_eq, hv_eq]
  have h10 : Valued.v ((Matrix.GeneralLinearGroup.map f g : Matrix (Fin 2) (Fin 2) (New.LocField w)) 1 0) =
      Valued.v ((g : Matrix (Fin 2) (Fin 2) (New.LocField u)) 1 0) := by
    change Valued.v (f (g.val 1 0)) = _; exact hv_eq _
  have hmax : g ∈ locMaxCompact u ↔ Matrix.GeneralLinearGroup.map f g ∈ locMaxCompact w := by
    constructor
    · rintro ⟨M, hM⟩
      let fInt : New.LocInt u →+* New.LocInt w :=
        (f.comp (algebraMap (New.LocInt u) (New.LocField u))).codRestrict (New.LocInt w).toSubring
          fun x ↦ (New.v_locMap_le_one_iff (algebraMap F L) hw).mpr (New.mem_LocInt.mp x.prop)
      exact ⟨Matrix.GeneralLinearGroup.map fInt M, Units.ext <| Matrix.ext fun i j ↦ by
        change algebraMap (New.LocInt w) (New.LocField w) (fInt (M.val i j)) = f (g.val i j)
        rw [← hM]; rfl⟩
    · intro hmw
      obtain ⟨hent, hdet⟩ := entries_of_mem_locMaxCompact hmw
      refine mem_locMaxCompact_of_entries g (fun i j ↦ ?_) ?_
      · rw [← hv_eq]; exact hent i j
      · have hdet_eq : f g.val.det = (Matrix.GeneralLinearGroup.map f g).val.det := by
          change f g.val.det = (f.mapMatrix g.val).det
          exact RingHom.map_det f g.val
        rw [← hv_eq, hdet_eq]
        exact hdet
  constructor
  · rintro ⟨⟨M, hM, hg10⟩, hg11⟩
    obtain ⟨Mw, hMw⟩ := hmax.mp ⟨M, hM⟩
    exact ⟨⟨Mw, hMw, h10 ▸ hg10⟩, h11 ▸ hg11⟩
  · rintro ⟨⟨Mw, hMw, hgw10⟩, hgw11⟩
    obtain ⟨M, hM⟩ := hmax.mpr ⟨Mw, hMw⟩
    exact ⟨⟨M, hM, h10 ▸ hgw10⟩, h11 ▸ hgw11⟩

lemma finite_decompQuotient_loc {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {L : Subgroup G} (hopen : IsOpen (L : Set G)) (hcomp : IsCompact (L : Set G)) (g₀ : G) :
    Finite (DecompQuotient L L g₀) := by
  let O : Set G := (fun x : G ↦ g₀⁻¹ * x * g₀) ⁻¹' (L : Set G)
  have hO : IsOpen O := hopen.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  obtain ⟨s, hsL, hs_fin, hs_cov⟩ := hcomp.elim_finite_subcover_image
    (fun c _ ↦ hO.preimage (continuous_const_mul c⁻¹)) (fun x hx ↦ Set.mem_biUnion hx (by simp [O]))
  have _ := hs_fin.to_subtype
  refine Finite.of_surjective (fun c : s ↦ QuotientGroup.mk ⟨c.1, hsL c.2⟩) fun q ↦ ?_
  obtain ⟨c, hc, hmem⟩ := Set.mem_iUnion₂.mp (hs_cov q.out.2)
  refine ⟨⟨c, hc⟩, ?_⟩
  rw [← QuotientGroup.out_eq' q, QuotientGroup.eq, Subgroup.mem_subgroupOf,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_inv,
    ConjAct.ofConjAct_toConjAct, inv_inv]
  exact hmem

lemma quatHeckeOp_eq_sum_decomp_v0 {F : Type} [Field F] [NumberField F]
    {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {u : New.FinPlace F}
    {φ_u : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {L_u : Subgroup (GL (Fin 2) (New.LocField u))} (hlev : IsLocalLevelAt D K u φ_u L_u)
    (g₀ : GL (Fin 2) (New.LocField u)) [Fintype (DecompQuotient L_u L_u g₀)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {f : D.QuatAdelic → V}
    (hf : ∀ k ∈ K, ∀ g, f (g * k) = f g) :
    quatHeckeOp (quatLocEmb D u φ_u g₀) K f =
      ∑ q : DecompQuotient L_u L_u g₀, quatRightTranslate (quatLocEmb D u φ_u (q.out * g₀)) f := by
  refine quatHeckeOp_eq_sum_of_local_reps hlev (fun q ↦ ⟨q.out, q.out.2, 1, L_u.one_mem, by simp⟩)
    (fun k hk ↦ ⟨QuotientGroup.mk ⟨k, hk⟩, ?_⟩) (fun q₁ q₂ hq ↦ ?_) hf
  · obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul ((ConjAct.toConjAct g₀ • L_u).subgroupOf L_u) ⟨k, hk⟩
    have hout : (QuotientGroup.mk ⟨k, hk⟩ : DecompQuotient L_u L_u g₀).out = k * n := by
      simpa [Subgroup.coe_mul] using congrArg Subtype.val hn
    have hn' := n.2
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
      ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv] at hn'
    rw [show ((QuotientGroup.mk ⟨k, hk⟩ : DecompQuotient L_u L_u g₀).out * g₀)⁻¹ * (k * g₀) =
      (g₀⁻¹ * (n : GL (Fin 2) (New.LocField u)) * g₀)⁻¹ by rw [hout]; group]
    exact L_u.inv_mem hn'
  · rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq,
      Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
      ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]
    simpa [mul_assoc] using hq

lemma U0_sum_preserving_step {F : Type} [Field F] [NumberField F]
    {D : QuatAlg F} {k : ℕ} {φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u]
      Matrix (Fin 2) (Fin 2) (New.LocField u)}
    {v₀ : New.FinPlace F} {L0 : Subgroup (GL (Fin 2) (New.LocField v₀))}
    [Fintype (DecompQuotient L0 L0 (TauCeti.diagGL ![New.uniformizer v₀, 1]))]
    (α_v0 : ℂ) {u : New.FinPlace F} (huv0 : v₀ ≠ u) (x_u : (New.LocField u)ˣ)
    (c₁ c₂ : ℂ) (f : DefiniteQuatFn D (QuatWeight.parallel k))
    (hfP : (∑ q : DecompQuotient L0 L0 (TauCeti.diagGL ![New.uniformizer v₀, 1]),
        quatRightTranslate (quatLocEmb D v₀ (φ v₀)
          (q.out.1 * TauCeti.diagGL ![New.uniformizer v₀, 1])) f) = α_v0 • f) :
    (∑ q : DecompQuotient L0 L0 (TauCeti.diagGL ![New.uniformizer v₀, 1]),
        quatRightTranslate (quatLocEmb D v₀ (φ v₀)
          (q.out.1 * TauCeti.diagGL ![New.uniformizer v₀, 1]))
          (c₁ • f + c₂ • quatRightTranslate (D.diagAtPlace u (φ u) 1 x_u) f)) =
      α_v0 • (c₁ • f + c₂ • quatRightTranslate (D.diagAtPlace u (φ u) 1 x_u) f) := by
  let U0_sum (g : DefiniteQuatFn D (QuatWeight.parallel k)) :=
    ∑ q : DecompQuotient L0 L0 (TauCeti.diagGL ![New.uniformizer v₀, 1]),
      quatRightTranslate (quatLocEmb D v₀ (φ v₀)
        (q.out.1 * TauCeti.diagGL ![New.uniformizer v₀, 1])) g
  set R_u := quatRightTranslate (V := QuatWeightSpace F (QuatWeight.parallel k))
    (D.diagAtPlace u (φ u) 1 x_u)
  have hcomm (q : DecompQuotient L0 L0 (TauCeti.diagGL ![New.uniformizer v₀, 1])) :
      quatRightTranslate (quatLocEmb D v₀ (φ v₀) (q.out.1 * TauCeti.diagGL ![New.uniformizer v₀, 1]))
        (R_u f) = R_u (quatRightTranslate (quatLocEmb D v₀ (φ v₀)
          (q.out.1 * TauCeti.diagGL ![New.uniformizer v₀, 1])) f) := by
    ext1 g; change f ((g * _) * _) = f ((g * _) * _)
    dsimp only [quatLocEmb, QuatAlg.diagAtPlace, MonoidHom.comp_apply]
    rw [mul_assoc, (commute_singleQuatUnit D huv0 _ _).eq, ← mul_assoc]
  have hU_Ru : U0_sum (R_u f) = R_u (U0_sum f) := by
    dsimp only [U0_sum]
    rw [Finset.sum_congr rfl fun q _ ↦ hcomm q, map_sum]
  have hU_add : U0_sum (c₁ • f + c₂ • R_u f) = c₁ • U0_sum f + c₂ • U0_sum (R_u f) := by
    dsimp only [U0_sum]
    have h1 : ∀ q : DecompQuotient L0 L0 (TauCeti.diagGL ![New.uniformizer v₀, 1]),
        quatRightTranslate (quatLocEmb D v₀ (φ v₀)
          (q.out.1 * TauCeti.diagGL ![New.uniformizer v₀, 1])) (c₁ • f + c₂ • R_u f) =
        c₁ • quatRightTranslate (quatLocEmb D v₀ (φ v₀)
          (q.out.1 * TauCeti.diagGL ![New.uniformizer v₀, 1])) f +
        c₂ • quatRightTranslate (quatLocEmb D v₀ (φ v₀)
          (q.out.1 * TauCeti.diagGL ![New.uniformizer v₀, 1])) (R_u f) := fun q ↦ by
      rw [map_add, map_smul, map_smul]
    rw [Finset.sum_congr rfl fun q _ ↦ h1 q, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  have hfP' : U0_sum f = α_v0 • f := hfP
  change U0_sum (c₁ • f + c₂ • R_u f) = α_v0 • (c₁ • f + c₂ • R_u f)
  rw [hU_add, hU_Ru, hfP', map_smul, smul_add, smul_comm c₁ α_v0, smul_comm c₂ α_v0, ← smul_add]

end V0OrderLevelSetupAux

end Lib.HilbertGalois.BaseChange
