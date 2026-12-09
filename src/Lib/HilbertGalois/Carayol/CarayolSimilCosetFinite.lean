module

public import Lib.HilbertGalois.Carayol.CarayolSimilGroup
import Lib.HilbertGalois.Carayol.CarayolQuatDoubleCoset
import Lib.HilbertGalois.Carayol.CarayolSimilDecompAux
import Lib.HilbertGalois.Carayol.CarayolSimilOrderAux
import Lib.HilbertGalois.Carayol.CarayolSimilShrink
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section
noncomputable section

open NumberField
open scoped Quaternion NumberField

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Finiteness of `G'(ℚ)⁺ \ G'(𝔸_f) / K'`**: for any indefinite `D / F` with `2 ≤ [F : ℚ]`,
`d ≡ 3 [MOD 4]`, order `𝒪`, and open subgroup `K' ≤ G'(𝔸_f)`, finitely many representatives cover
all double cosets `G'(ℚ)⁺ · s · K'` inside `G'(𝔸_f)`. -/
theorem finite_doubleCoset_carayolSimil {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF2 : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K' : Subgroup (carayolSimilAdelic D d)} (hK' : IsOpen (K' : Set (carayolSimilAdelic D d))) :
    ∃ S : Finset (carayolSimilAdelic D d), ∀ g : carayolSimilAdelic D d,
      ∃ (γ : (carayolAlg D (cmCompositum F d))ˣ) (hγ : γ ∈ carayolSimilRatPos D d)
        (s : carayolSimilAdelic D d) (_ : s ∈ S) (k : carayolSimilAdelic D d) (_ : k ∈ K'),
        g = ⟨Units.map (carayolDiagEmbE D (cmCompositum F d)).toMonoidHom γ,
          diagEmbE_mem_carayolSimilAdelic hγ⟩ * s * k := by
  classical
  let E := cmCompositum F d
  have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  have hF := cmCompositum_star_algebraMap F d
  let ιE : (New.𝔸f E)ˣ →* carayolAdelicUnits D E := Units.map (carayolCMInclAdelic D E).toMonoidHom
  let ιD : D.QuatAdelic →* carayolAdelicUnits D E := carayolQuatInclAdelic D E
  -- 1. Shrink `K'` to a product neighborhood `V * V ⊆ W` and pick a congruence level `M₀ > 0`.
  obtain ⟨W, V, M₀, hM₀_ne, hKW, hVV, hM₀_unit⟩ := carayolSimil_shrink_nhds 𝒪 d hK'
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero hM₀_ne
  -- 2. Open subgroups `K_E ≤ (New.𝔸f E)ˣ` and `K_D ≤ D.adelicOrderUnits 𝒪` mapping into `V`.
  let K_E : Subgroup (New.𝔸f (cmCompositum F d))ˣ := finAdeleCongr (cmCompositum F d) M₀
  have hK_E_open : IsOpen (K_E : Set (New.𝔸f (cmCompositum F d))ˣ) :=
    isOpen_finAdeleCongr (cmCompositum F d) hM₀_ne
  have hK_E_V : ∀ e ∈ K_E, ιE e ∈ V := by
    intro e ⟨⟨y, hy, hy_eq⟩, ⟨y', hy', hy'_eq⟩⟩
    have hcm (r : New.𝔸f E) (hr : r ∈ New.Ô E) : carayolCMInclAdelic D E r ∈ adelicCarayolOrder 𝒪 d :=
      fun w ↦ Subring.subset_closure (Or.inl ⟨⟨r w, New.mem_LocInt.mpr (New.mem_Ô.mp hr w)⟩, rfl⟩)
    refine hM₀_unit (ιE e) ⟨carayolCMInclAdelic D E y, hcm y hy, ?_⟩
      ⟨carayolCMInclAdelic D E y', hcm y' hy', ?_⟩
    · change carayolCMInclAdelic D E e.val = _; rw [hy_eq, map_add, map_one, map_zsmul]
    · change carayolCMInclAdelic D E e⁻¹.val = _; rw [hy'_eq, map_add, map_one, map_zsmul]
  let S_D := quatAdelicOrderSubring D 𝒪
  let K_D : Subgroup D.QuatAdelic := quatAdelicCongr D 𝒪 M₀
  have hK_D_le : K_D ≤ D.adelicOrderUnits 𝒪 := fun q ⟨⟨y, hy, hy_eq⟩, ⟨y', hy', hy'_eq⟩⟩ v ↦
    ⟨by change quatMap (New.evalAt v) q.val ∈ _; rw [hy_eq]; exact S_D.add_mem S_D.one_mem (S_D.toAddSubgroup.zsmul_mem hy _) v,
     by change quatMap (New.evalAt v) q⁻¹.val ∈ _; rw [hy'_eq]; exact S_D.add_mem S_D.one_mem (S_D.toAddSubgroup.zsmul_mem hy' _) v⟩
  have hK_D_open : IsOpen (K_D : Set D.QuatAdelic) := isOpen_quatAdelicCongr D 𝒪 hM₀_ne
  have hK_D_V : ∀ q ∈ K_D, ιD q ∈ V := by
    intro q ⟨⟨y, hy, hy_eq⟩, ⟨y', hy', hy'_eq⟩⟩
    refine hM₀_unit (ιD q) ⟨carayolQuatInclRing D E y, carayolQuatInclRing_mem_adelicOrder 𝒪 d hy, ?_⟩
      ⟨carayolQuatInclRing D E y', carayolQuatInclRing_mem_adelicOrder 𝒪 d hy', ?_⟩
    · change carayolQuatInclRing D E q.val = _; rw [hy_eq, map_add, map_one, map_zsmul]
    · change carayolQuatInclRing D E q⁻¹.val = _; rw [hy'_eq, map_add, map_one, map_zsmul]
  -- 2. Pick `N₂` clearing denominators of `.re` on `adelicCarayolOrder` so `quatNrd` on `adelicOrderUnits` lands in `Ô F`.
  have hre_cont : Continuous (QuaternionAlgebra.re : carayolAdelicAlg D E → New.𝔸f E) :=
    (continuous_apply 0).comp (continuous_induced_dom :
      Continuous (QuaternionAlgebra.equivTuple
        (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
        (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b)))
  obtain ⟨N₂, hN₂_ne, hN₂⟩ := New.exists_natCast_smul_mem_of_isCompact E
    ((isCompact_adelicCarayolOrder 𝒪 d).image hre_cont) (New.isOpen_Ô.mem_nhds (zero_mem _))
  have hN₂' : ∀ y ∈ adelicCarayolOrder 𝒪 d, ((N₂ : ℤ) • y).re ∈ New.Ô E := fun y hy ↦ by
    have h := hN₂ y.re ⟨y, hy, rfl⟩
    simpa [show ((N₂ : ℤ) • y).re = (N₂ : New.𝔸f E) • y.re from
      by change (N₂ : ℤ) • y.re = _; simp [zsmul_eq_mul, smul_eq_mul]] using h
  -- 3. Finite-index unit subgroup `U_K` congruent to `1 mod M₀` and its square subgroup `U_sq`.
  let fOE : 𝓞 F →+* New.𝔸f E := (algebraMap E (New.𝔸f E)).comp ((algebraMap F E).comp (algebraMap (𝓞 F) F))
  let I_M : Ideal (𝓞 F) := Ideal.span {((M₀ : ℤ) : 𝓞 F)}
  let qMod : (𝓞 F)ˣ →* (𝓞 F ⧸ I_M)ˣ := Units.map (Ideal.Quotient.mk I_M).toMonoidHom
  let U_K : Subgroup (𝓞 F)ˣ := MonoidHom.ker qMod
  have hw_K_E (w : (𝓞 F)ˣ) (hw : w ∈ U_K) : Units.map fOE.toMonoidHom w ∈ K_E := by
    have hmem (u : (𝓞 F)ˣ) (hu : u ∈ U_K) : ∃ y ∈ New.Ô E, fOE u.val = 1 + (M₀ : ℤ) • y := by
      have hsub : (u : 𝓞 F) - 1 ∈ I_M := Ideal.Quotient.eq.mp (by
        have := hu; rw [MonoidHom.mem_ker] at this
        simpa [qMod, Units.ext_iff] using this)
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hsub
      refine ⟨fOE z, ?_, ?_⟩
      · change algebraMap E (New.𝔸f E) (algebraMap F E (algebraMap (𝓞 F) F z)) ∈ New.Ô E
        rw [← New.adeleMap_algebraMap (algebraMap F E)]
        exact (New.adeleMap_mem_Ô (f := algebraMap F E)).mpr (New.coe_mem_Ô z)
      have h1 : (u : 𝓞 F) = 1 + ((M₀ : ℤ) : 𝓞 F) * z := by linear_combination hz
      have h2 := congrArg fOE h1
      simpa [map_add, map_one, map_mul, map_intCast, zsmul_eq_mul] using h2
    exact ⟨hmem w hw, hmem w⁻¹ (U_K.inv_mem hw)⟩
  let sq : (𝓞 F)ˣ →* (𝓞 F)ˣ := powMonoidHom 2
  let U_sq : Subgroup (𝓞 F)ˣ := U_K.map sq
  have hU_sq_fin : Finite ((𝓞 F)ˣ ⧸ U_sq) := finite_unit_mod_congr_sq F hM₀_pos
  -- 4. Apply `finite_idele_doubleCoset` and `exists_finset_quatAdelic_doubleCoset`, then bucket by `(s_E, s_D, u_g / u₀ mod U_sq)`.
  obtain ⟨S_E, hS_E⟩ := finite_idele_doubleCoset (cmCompositum F d) K_E hK_E_open
  obtain ⟨S_D, hS_D⟩ := exists_finset_quatAdelic_doubleCoset hF2 hindef 𝒪 hK_D_open hK_D_le
  have hdecomp := carayolSimil_decomp_doubleCoset (D := D) (τ₀ := τ₀)
    hF (S_E := S_E) (K_E := K_E) (S_D := S_D) (K_D := K_D) hS_E hS_D
  have hkE_Ô (k : (New.𝔸f E)ˣ) (hk : k ∈ K_E) : k.val ∈ New.Ô E ∧ k⁻¹.val ∈ New.Ô E :=
    ⟨let ⟨y, hy, h⟩ := hk.1; h ▸ (New.Ô E).add_mem (New.Ô E).one_mem ((New.Ô E).toAddSubgroup.zsmul_mem hy _),
     let ⟨y', hy', h'⟩ := hk.2; h' ▸ (New.Ô E).add_mem (New.Ô E).one_mem ((New.Ô E).toAddSubgroup.zsmul_mem hy' _)⟩
  have hkD_Ô (k : D.QuatAdelic) (hk : k ∈ K_D) :
      quatNrd k.val ∈ New.Ô F ∧ quatNrd k⁻¹.val ∈ New.Ô F :=
    ⟨quatNrd_mem_Ô_of_adelicOrderUnits 𝒪 d N₂ hN₂_ne hN₂' k (hK_D_le hk),
     quatNrd_mem_Ô_of_adelicOrderUnits 𝒪 d N₂ hN₂_ne hN₂' k⁻¹ ((D.adelicOrderUnits 𝒪).inv_mem (hK_D_le hk))⟩
  -- 5. Fix one base representative `baseG p` for each nonempty `p ∈ S_E ×ˢ S_D`, then one `s` per `(p, q) ∈ (S_E ×ˢ S_D) ×ˢ univ`.
  let dg (g : carayolSimilAdelic D d) := Classical.choice (hdecomp g)
  let p_g (g : carayolSimilAdelic D d) : S_E ×ˢ S_D :=
    ⟨((dg g).s_E, (dg g).s_D), Finset.mem_product.mpr ⟨(dg g).hs_E, (dg g).hs_D⟩⟩
  let t_g (g : carayolSimilAdelic D d) : F :=
    (dg g).n_α.val * quatNrd (dg g).β.1.val / algebraMap ℚ F (dg g).c
  have hn_ne (g : carayolSimilAdelic D d) : (dg g).n_α.val * quatNrd (dg g).β.1.val ≠ 0 := by
    intro h0; rcases mul_eq_zero.mp h0 with h | h
    · exact (dg g).n_α.ne_zero h
    · have hp : 0 < HilbertModularForms.realEmb τ₀ (D.nrd (dg g).β.1.val) := (dg g).β.2
      rw [show D.nrd (dg g).β.1.val = 0 from h, map_zero] at hp; exact lt_irrefl 0 hp
  have hSameP_unit (g₁ g₂ : carayolSimilAdelic D d) (hp : p_g g₁ = p_g g₂) :
      ∃ u : (𝓞 F)ˣ, (u : F) = t_g g₁ / t_g g₂ := by
    have hsE_eq : (dg g₁).s_E = (dg g₂).s_E := congrArg (fun x ↦ x.1.1) hp
    have hsD_eq : (dg g₁).s_D = (dg g₂).s_D := congrArg (fun x ↦ x.1.2) hp
    exact simil_doubleCoset_diff_unit (dg g₁).s_E (dg g₁).s_D
      (Units.mk0 _ (hn_ne g₁)) (Units.mk0 _ (hn_ne g₂)) (dg g₁).c (dg g₂).c (dg g₁).hc (dg g₂).hc
      (dg g₁).ε (dg g₂).ε (dg g₁).k_E (dg g₂).k_E (hkE_Ô _ (dg g₁).hk_E) (hkE_Ô _ (dg g₂).hk_E)
      (dg g₁).k_D (dg g₂).k_D (hkD_Ô _ (dg g₁).hk_D) (hkD_Ô _ (dg g₂).hk_D)
      (dg g₁).hnorm_eq (by simpa [hsE_eq, hsD_eq] using (dg g₂).hnorm_eq)
  let baseG (p : S_E ×ˢ S_D) : carayolSimilAdelic D d :=
    if h : ∃ g₀, p_g g₀ = p then h.choose else 1
  have hbaseG_eq (g : carayolSimilAdelic D d) : p_g (baseG (p_g g)) = p_g g := by
    have hex : ∃ g₀, p_g g₀ = p_g g := ⟨g, rfl⟩
    simp only [baseG, dite_eq_left hex]; exact hex.choose_spec
  let _ : Fintype ((𝓞 F)ˣ ⧸ U_sq) := Fintype.ofFinite _
  let u_of (g : carayolSimilAdelic D d) : (𝓞 F)ˣ :=
    (hSameP_unit g (baseG (p_g g)) (hbaseG_eq g).symm).choose
  have hu_of (g : carayolSimilAdelic D d) : (u_of g : F) = t_g g / t_g (baseG (p_g g)) :=
    (hSameP_unit g (baseG (p_g g)) (hbaseG_eq g).symm).choose_spec
  let q_g (g : carayolSimilAdelic D d) : (𝓞 F)ˣ ⧸ U_sq := QuotientGroup.mk (u_of g)
  let bucket (b : (S_E ×ˢ S_D) × ((𝓞 F)ˣ ⧸ U_sq)) : Finset (carayolSimilAdelic D d) :=
    if h : ∃ g, p_g g = b.1 ∧ q_g g = b.2 then {h.choose} else ∅
  refine ⟨Finset.univ.biUnion bucket, fun g ↦ ?_⟩
  have hEx : ∃ s, p_g s = p_g g ∧ q_g s = q_g g := ⟨g, rfl, rfl⟩
  let s := hEx.choose
  have hs_mem : s ∈ Finset.univ.biUnion bucket := Finset.mem_biUnion.mpr
    ⟨(p_g g, q_g g), Finset.mem_univ _, by dsimp only [bucket]; rw [dite_eq_left hEx]; exact Finset.mem_singleton_self _⟩
  have hsp : p_g s = p_g g := hEx.choose_spec.1
  have hsq : q_g s = q_g g := hEx.choose_spec.2
  have hu₁ : ((u_of g : (𝓞 F)ˣ).val : F) = t_g g / t_g (baseG (p_g g)) := hu_of g
  have hu₂ : ((u_of s : (𝓞 F)ˣ).val : F) = t_g s / t_g (baseG (p_g g)) := by
    simpa [hsp] using hu_of s
  obtain ⟨w, hw_K, hw_sq⟩ := QuotientGroup.eq.mp hsq
  have hw_eq : (w.val : F) ^ 2 = t_g g / t_g s := by
    have hsq1 : (w.val : F) ^ 2 = (((u_of s)⁻¹ : (𝓞 F)ˣ).val : F) * ((u_of g : (𝓞 F)ˣ).val : F) := by
      have := congrArg (fun x : (𝓞 F)ˣ ↦ ((x : 𝓞 F) : F)) hw_sq
      simpa [sq, powMonoidHom_apply] using this
    have hs_inv : (((u_of s)⁻¹ : (𝓞 F)ˣ).val : F) = ((u_of s : (𝓞 F)ˣ).val : F)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    have ht_ne : t_g (baseG (p_g g)) ≠ 0 := div_ne_zero (hn_ne _) (by simp [(dg _).hc.ne'])
    rw [hsq1, hs_inv, hu₁, hu₂, inv_div, mul_comm, div_mul_div_cancel₀ ht_ne]
  let γ₀ (x : carayolSimilAdelic D d) : (carayolAlg D E)ˣ :=
    Units.map (algebraMap E (carayolAlg D E)).toMonoidHom (dg x).α *
      Units.map (quatMap (algebraMap F E)).toMonoidHom (dg x).β.1
  let wE : (carayolAlg D E)ˣ := Units.map (algebraMap (𝓞 F) (carayolAlg D E)).toMonoidHom w
  let γ_rat : (carayolAlg D E)ˣ := wE⁻¹ * γ₀ g * (γ₀ s)⁻¹
  have hγ_rat : γ_rat ∈ carayolSimilRatPos D d :=
    carayolSimil_gamma_rat_pos (dg g).α (dg s).α (dg g).β (dg s).β (dg g).n_α (dg s).n_α
      (dg g).hn_α (dg s).hn_α (dg g).c (dg s).c (dg g).hc (dg s).hc w hw_eq
  let γ_sim : carayolSimilAdelic D d :=
    ⟨Units.map (carayolDiagEmbE D E).toMonoidHom γ_rat, diagEmbE_mem_carayolSimilAdelic hγ_rat⟩
  let k : carayolSimilAdelic D d := s⁻¹ * γ_sim⁻¹ * g
  refine ⟨γ_rat, hγ_rat, s, hs_mem, k, ?_, ?_⟩
  · refine (hKW k).mpr ?_
    have hιE_cent (r : (New.𝔸f E)ˣ) (z : carayolAdelicUnits D E) : ιE r * z = z * ιE r := by
      ext1; rcases z.val with ⟨_, _, _, _⟩
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [ιE, carayolCMInclAdelic] <;> ring
    let wU := Units.map fOE.toMonoidHom w
    have hw_diag : Units.map (carayolDiagEmbE D E).toMonoidHom wE⁻¹ = ιE wU⁻¹ := by
      dsimp only [wE, wU]; rw [← map_inv, ← map_inv]; ext1
      change carayolDiagEmbE D E (algebraMap (𝓞 F) (carayolAlg D E) w⁻¹.val) =
        carayolCMInclAdelic D E (fOE w⁻¹.val)
      rw [IsScalarTower.algebraMap_apply (𝓞 F) F (carayolAlg D E),
        IsScalarTower.algebraMap_apply F E (carayolAlg D E)]; rfl
    have hγ_diag : (γ_sim.1 : carayolAdelicUnits D E) =
        ιE wU⁻¹ * Units.map (carayolDiagEmbE D E).toMonoidHom (γ₀ g) *
          (Units.map (carayolDiagEmbE D E).toMonoidHom (γ₀ s))⁻¹ := by
      change Units.map (carayolDiagEmbE D E).toMonoidHom (wE⁻¹ * γ₀ g * (γ₀ s)⁻¹) = _
      rw [map_mul, map_mul, hw_diag, map_inv, map_inv]
    have hsE_eq : (dg s).s_E = (dg g).s_E := congrArg (fun x ↦ x.1.1) hsp
    have hsD_eq : (dg s).s_D = (dg g).s_D := congrArg (fun x ↦ x.1.2) hsp
    have hs1 : s.1 = Units.map (carayolDiagEmbE D E).toMonoidHom (γ₀ s) *
        (ιE (dg g).s_E * ιD (dg g).s_D) * (ιE (dg s).k_E * ιD (dg s).k_D) := by
      rw [← hsE_eq, ← hsD_eq]; exact (dg s).hg_eq
    have hk_eq := doubleCoset_k_eq ιE ιD hιE_cent s.1 g.1 γ_sim.1
      (Units.map (carayolDiagEmbE D E).toMonoidHom (γ₀ s))
      (Units.map (carayolDiagEmbE D E).toMonoidHom (γ₀ g))
      (ιE (dg g).s_E * ιD (dg g).s_D) wU (dg s).k_E (dg g).k_E (dg s).k_D (dg g).k_D
      hs1 (dg g).hg_eq hγ_diag
    change k.1 = _ at hk_eq
    rw [hk_eq]
    exact hVV _ (hK_E_V _ (K_E.mul_mem (K_E.mul_mem (K_E.inv_mem (dg s).hk_E) (hw_K_E w hw_K)) (dg g).hk_E))
      _ (hK_D_V _ (K_D.mul_mem (K_D.inv_mem (dg s).hk_D) (dg g).hk_D))
  · apply Subtype.ext; change g.1 = γ_sim.1 * s.1 * (s.1⁻¹ * γ_sim.1⁻¹ * g.1); group

end Lib.HilbertGalois.Carayol
