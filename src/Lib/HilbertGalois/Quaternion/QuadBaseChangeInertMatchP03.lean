module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP02
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section Unfolding

lemma tsum_doubleCoset_commensIndex_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G]
    (Z K U₀ Λ : Subgroup G)
    (hZ_comm : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a)
    (hZ_closed : IsClosed (Z : Set G))
    (hU_le : U₀ ≤ Z) (hU_cpt : IsCompact (U₀ : Set G))
    (hU_max : ∀ V : Subgroup G, V ≤ Z → IsCompact (V : Set G) → V ≤ U₀)
    (hΛ_le : Λ ≤ Z) (hΛU : ∀ z ∈ Z, ∃ l ∈ Λ, ∃ u ∈ U₀, z = l * u)
    (hΛU_disj : ∀ x, x ∈ Λ → x ∈ U₀ → x = 1)
    (hK_open : IsOpen (K : Set G)) (hK_cpt : IsCompact (K : Set G))
    (f : G → ℂ)
    (hf_inv : ∀ a b : G, DoubleCoset.mk Z K a = DoubleCoset.mk Z K b → f a = f b)
    (hf_fin : {x : DoubleCoset.Quotient (Λ : Set G) (K : Set G) | f x.out ≠ 0}.Finite) :
    ∑' q : DoubleCoset.Quotient (Z : Set G) (K : Set G),
      commensIndex (maxCompactSubgroup Z) (Z ⊓ K.map (MulAut.conj q.out).toMonoidHom) * f q.out =
    ∑' x : DoubleCoset.Quotient (Λ : Set G) (K : Set G), f x.out := by
  classical
  have hmax : maxCompactSubgroup Z = U₀ :=
    maxCompactSubgroup_eq_of_isCompact hU_le hU_cpt hU_max
  let H : G → Subgroup G := fun g ↦ Z ⊓ K.map (MulAut.conj g).toMonoidHom
  have hH_le (g : G) : H g ≤ U₀ := by
    refine hU_max (H g) inf_le_left ?_
    have hKg_cpt : IsCompact ((K.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) := by
      have himg : ((K.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) =
          (fun k : G ↦ g * k * g⁻¹) '' (K : Set G) := by
        ext y; simp [MulAut.conj_apply]
      rw [himg]
      exact hK_cpt.image ((continuous_const.mul continuous_id).mul continuous_const)
    exact hKg_cpt.of_isClosed_subset (hZ_closed.inter hKg_cpt.isClosed) Set.inter_subset_right
  have hH_fin (g : G) : Finite (U₀ ⧸ (H g).subgroupOf U₀) := by
    have hKg_open : IsOpen ((K.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) := by
      have himg : ((K.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) =
          (fun y : G ↦ g⁻¹ * y * g) ⁻¹' (K : Set G) := by
        ext y
        simp only [SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Set.mem_preimage]
        exact ⟨fun ⟨k, hk, heq⟩ ↦ by
            have hconj : g⁻¹ * ((MulAut.conj g) k) * g = k := by
              rw [MulAut.conj_apply]; group
            rw [← heq, hconj]; exact hk,
          fun hk ↦ ⟨g⁻¹ * y * g, hk, by rw [MulAut.conj_apply]; group⟩⟩
      rw [himg]
      exact hK_open.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    let _ : DiscreteTopology (U₀ ⧸ (H g).subgroupOf U₀) := by
      refine QuotientGroup.discreteTopology ?_
      rw [show ((H g).subgroupOf U₀ : Set U₀) = ((↑) : U₀ → G) ⁻¹' (H g : Set G) from rfl]
      change IsOpen (((↑) : U₀ → G) ⁻¹' ((Z : Set G) ∩ (K.map (MulAut.conj g).toMonoidHom : Set G)))
      rw [Set.preimage_inter]
      have hz_univ : ((↑) : U₀ → G) ⁻¹' (Z : Set G) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun u ↦ hU_le u.2
      rw [hz_univ, Set.univ_inter]
      exact hKg_open.preimage continuous_subtypeVal
    let _ : CompactSpace U₀ := isCompact_iff_compactSpace.mp hU_cpt
    exact finite_of_compact_of_discrete
  let p : DoubleCoset.Quotient (Λ : Set G) (K : Set G) → DoubleCoset.Quotient (Z : Set G) (K : Set G) :=
    Quotient.map' id fun a b hab ↦
      let ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.rel_iff.mp hab
      DoubleCoset.rel_iff.mpr ⟨x, hΛ_le hx, y, hy, hxy⟩
  have hp_mk (g : G) : p (DoubleCoset.mk Λ K g) = DoubleCoset.mk Z K g := rfl
  have h_ex : ∃ e_all : (Σ q : DoubleCoset.Quotient (Z : Set G) (K : Set G),
      U₀ ⧸ (H q.out).subgroupOf U₀) ≃ DoubleCoset.Quotient (Λ : Set G) (K : Set G),
      ∀ q r, f (e_all ⟨q, r⟩).out = f q.out := by
    have fibEquiv (q : DoubleCoset.Quotient (Z : Set G) (K : Set G)) :
        (U₀ ⧸ (H q.out).subgroupOf U₀) ≃
          {x : DoubleCoset.Quotient (Λ : Set G) (K : Set G) // p x = q} :=
      Equiv.ofBijective
        (fun r ↦ Quotient.liftOn' r
          (fun u ↦ ⟨DoubleCoset.mk Λ K (u.1 * q.out), by
            rw [hp_mk]
            have hq : DoubleCoset.mk Z K q.out = q := Quotient.out_eq q
            conv_rhs => rw [← hq]
            exact DoubleCoset.eq.mpr ⟨u.1⁻¹, hU_le (U₀.inv_mem u.2), 1, K.one_mem, by group⟩⟩)
          fun u₁ u₂ hu ↦ Subtype.ext <| DoubleCoset.eq.mpr <| by
            have hk : (u₁⁻¹ * u₂).1 ∈ K.map (MulAut.conj q.out).toMonoidHom :=
              (QuotientGroup.leftRel_apply.mp hu).2
            simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hk
            obtain ⟨k, hkK, hk_eq⟩ := hk
            refine ⟨1, Λ.one_mem, k, hkK, ?_⟩
            have hk_eq' : q.out * k * q.out⁻¹ = u₁.1⁻¹ * u₂.1 := hk_eq
            calc u₂.1 * q.out = u₁.1 * (u₁.1⁻¹ * u₂.1) * q.out := by group
              _ = u₁.1 * (q.out * k * q.out⁻¹) * q.out := by rw [hk_eq']
              _ = 1 * (u₁.1 * q.out) * k := by group)
        ⟨fun r₁ r₂ hr ↦ by
          induction r₁ using QuotientGroup.induction_on with | _ u₁ =>
          induction r₂ using QuotientGroup.induction_on with | _ u₂ =>
          have hmk : DoubleCoset.mk Λ K (u₁.1 * q.out) =
              DoubleCoset.mk Λ K (u₂.1 * q.out) := congrArg Subtype.val hr
          obtain ⟨l, hl, k, hk, heq⟩ := DoubleCoset.eq.mp hmk
          have hmem_K : u₂.1 * u₁.1⁻¹ * l⁻¹ ∈ K.map (MulAut.conj q.out).toMonoidHom := by
            refine ⟨k, hk, ?_⟩
            simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
            have h1 : l⁻¹ * u₂.1 = u₂.1 * l⁻¹ :=
              hZ_comm l⁻¹ (hΛ_le (Λ.inv_mem hl)) u₂.1 (hU_le u₂.2)
            have h2 : u₁.1⁻¹ * (u₂.1 * l⁻¹) = (u₂.1 * l⁻¹) * u₁.1⁻¹ :=
              hZ_comm u₁.1⁻¹ (hU_le (U₀.inv_mem u₁.2)) (u₂.1 * l⁻¹)
                (Z.mul_mem (hU_le u₂.2) (hΛ_le (Λ.inv_mem hl)))
            calc q.out * k * q.out⁻¹
                = u₁.1⁻¹ * l⁻¹ * (l * (u₁.1 * q.out) * k) * q.out⁻¹ := by group
              _ = u₁.1⁻¹ * l⁻¹ * (u₂.1 * q.out) * q.out⁻¹ := by rw [← heq]
              _ = u₁.1⁻¹ * (l⁻¹ * u₂.1) := by group
              _ = u₁.1⁻¹ * (u₂.1 * l⁻¹) := by rw [h1]
              _ = u₂.1 * l⁻¹ * u₁.1⁻¹ := h2
              _ = u₂.1 * u₁.1⁻¹ * l⁻¹ := by
                have h3 := hZ_comm l⁻¹ (hΛ_le (Λ.inv_mem hl)) u₁.1⁻¹ (hU_le (U₀.inv_mem u₁.2))
                calc u₂.1 * l⁻¹ * u₁.1⁻¹ = u₂.1 * (l⁻¹ * u₁.1⁻¹) := by group
                  _ = u₂.1 * (u₁.1⁻¹ * l⁻¹) := by rw [h3]
                  _ = u₂.1 * u₁.1⁻¹ * l⁻¹ := by group
          have hmem_Z : u₂.1 * u₁.1⁻¹ * l⁻¹ ∈ Z :=
            Z.mul_mem (Z.mul_mem (hU_le u₂.2) (hU_le (U₀.inv_mem u₁.2))) (hΛ_le (Λ.inv_mem hl))
          have hmem_U : u₂.1 * u₁.1⁻¹ * l⁻¹ ∈ U₀ := hH_le q.out ⟨hmem_Z, hmem_K⟩
          have hl_U : l ∈ U₀ := by
            have hl1 : l = (u₂.1 * u₁.1⁻¹ * l⁻¹)⁻¹ * (u₂.1 * u₁.1⁻¹) := by group
            rw [hl1]
            exact U₀.mul_mem (U₀.inv_mem hmem_U) (U₀.mul_mem u₂.2 (U₀.inv_mem u₁.2))
          obtain rfl : l = 1 := hΛU_disj l hl hl_U
          apply QuotientGroup.eq.mpr
          have hcomm := hZ_comm u₁.1⁻¹ (hU_le (U₀.inv_mem u₁.2)) u₂.1 (hU_le u₂.2)
          have hk' : u₁.1⁻¹ * u₂.1 ∈ K.map (MulAut.conj q.out).toMonoidHom := by
            rw [hcomm]; simpa using hmem_K
          exact ⟨Z.mul_mem (hU_le (U₀.inv_mem u₁.2)) (hU_le u₂.2), hk'⟩,
        fun ⟨x, hx⟩ ↦ by
          have hx' : DoubleCoset.mk Z K x.out = DoubleCoset.mk Z K q.out := by
            have hx_out : DoubleCoset.mk Λ K x.out = x := Quotient.out_eq x
            have hq_out : DoubleCoset.mk Z K q.out = q := Quotient.out_eq q
            change DoubleCoset.mk Z K x.out = DoubleCoset.mk Z K q.out
            calc DoubleCoset.mk Z K x.out = p (DoubleCoset.mk Λ K x.out) := (hp_mk x.out).symm
              _ = p x := by rw [hx_out]
              _ = q := hx
              _ = DoubleCoset.mk Z K q.out := hq_out.symm
          obtain ⟨z, hz, k, hk, heq⟩ := DoubleCoset.eq.mp hx'
          obtain ⟨l, hl, u, hu, rfl⟩ := hΛU z hz
          refine ⟨QuotientGroup.mk ⟨u⁻¹, U₀.inv_mem hu⟩, Subtype.ext ?_⟩
          change DoubleCoset.mk Λ K (u⁻¹ * q.out) = x
          rw [← (Quotient.out_eq x : DoubleCoset.mk Λ K x.out = x)]
          apply DoubleCoset.eq.mpr
          refine ⟨l⁻¹, Λ.inv_mem hl, k⁻¹, K.inv_mem hk, ?_⟩
          have hcomm : l⁻¹ * u⁻¹ = u⁻¹ * l⁻¹ :=
            hZ_comm l⁻¹ (hΛ_le (Λ.inv_mem hl)) u⁻¹ (hU_le (U₀.inv_mem hu))
          calc x.out = (l * u)⁻¹ * (l * u * x.out * k) * k⁻¹ := by group
            _ = u⁻¹ * l⁻¹ * q.out * k⁻¹ := by rw [← heq]; group
            _ = l⁻¹ * (u⁻¹ * q.out) * k⁻¹ := by rw [← hcomm]; group⟩
    refine ⟨(Equiv.sigmaCongrRight fibEquiv).trans (Equiv.sigmaFiberEquiv p), fun q r ↦ ?_⟩
    apply hf_inv
    have hp_eq : p ((Equiv.sigmaCongrRight fibEquiv).trans (Equiv.sigmaFiberEquiv p) ⟨q, r⟩) = q :=
      (fibEquiv q r).2
    have h1 : DoubleCoset.mk Λ K
        (((Equiv.sigmaCongrRight fibEquiv).trans (Equiv.sigmaFiberEquiv p) ⟨q, r⟩).out) =
        (Equiv.sigmaCongrRight fibEquiv).trans (Equiv.sigmaFiberEquiv p) ⟨q, r⟩ :=
      Quotient.out_eq _
    have h2 : DoubleCoset.mk Z K q.out = q := Quotient.out_eq _
    calc DoubleCoset.mk Z K
          (((Equiv.sigmaCongrRight fibEquiv).trans (Equiv.sigmaFiberEquiv p) ⟨q, r⟩).out)
        = p (DoubleCoset.mk Λ K
            (((Equiv.sigmaCongrRight fibEquiv).trans (Equiv.sigmaFiberEquiv p) ⟨q, r⟩).out)) :=
          (hp_mk _).symm
      _ = p ((Equiv.sigmaCongrRight fibEquiv).trans (Equiv.sigmaFiberEquiv p) ⟨q, r⟩) := by rw [h1]
      _ = q := hp_eq
      _ = DoubleCoset.mk Z K q.out := h2.symm
  obtain ⟨e_all, hval⟩ := h_ex
  have hf_summable : Summable (fun x : DoubleCoset.Quotient (Λ : Set G) (K : Set G) ↦ f x.out) :=
    summable_of_ne_finset_zero (s := hf_fin.toFinset) fun x hx ↦
      by_contra fun hne ↦ hx (hf_fin.mem_toFinset.mpr hne)
  have hf_sigma_summable : Summable (fun pr : Σ q : DoubleCoset.Quotient (Z : Set G) (K : Set G),
      U₀ ⧸ (H q.out).subgroupOf U₀ ↦ f (e_all pr).out) :=
    (Equiv.summable_iff e_all).mpr hf_summable
  have hf_const_summable : Summable (fun pr : Σ q : DoubleCoset.Quotient (Z : Set G) (K : Set G),
      U₀ ⧸ (H q.out).subgroupOf U₀ ↦ f pr.1.out) :=
    hf_sigma_summable.congr fun ⟨q, r⟩ ↦ hval q r
  have h_eq1 : (∑' pr : (Σ q : DoubleCoset.Quotient (Z : Set G) (K : Set G),
      U₀ ⧸ (H q.out).subgroupOf U₀), f (e_all pr).out) =
      ∑' pr : (Σ q : DoubleCoset.Quotient (Z : Set G) (K : Set G),
        U₀ ⧸ (H q.out).subgroupOf U₀), f pr.1.out :=
    tsum_congr fun ⟨q, r⟩ ↦ hval q r
  rw [← Equiv.tsum_eq e_all (fun x ↦ f x.out), h_eq1, hf_const_summable.tsum_sigma']
  · refine tsum_congr fun q ↦ ?_
    let _ : Fintype (U₀ ⧸ (H q.out).subgroupOf U₀) := Fintype.ofFinite _
    rw [tsum_fintype]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, hmax, commensIndex_eq_natCard_of_le (hH_le q.out)]
  · intro b
    let _ : Fintype (U₀ ⧸ (H b.out).subgroupOf U₀) := Fintype.ofFinite _
    exact summable_of_ne_finset_zero (s := Finset.univ) fun x hx ↦ (hx (Finset.mem_univ x)).elim

lemma commensIndex_map_mulEquiv {G : Type*} [Group G] (e : G ≃* G)
    (A B : Subgroup G) :
    commensIndex (A.map e.toMonoidHom) (B.map e.toMonoidHom) = commensIndex A B := by
  have h_inf : A.map e.toMonoidHom ⊓ B.map e.toMonoidHom = (A ⊓ B).map e.toMonoidHom := by
    ext x; simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    exact ⟨fun ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩ ↦ ⟨a, ⟨ha, by rwa [e.injective (hae.trans hbe.symm)]⟩, hae⟩,
      fun ⟨x, ⟨hxA, hxB⟩, hxe⟩ ↦ ⟨⟨x, hxA, hxe⟩, ⟨x, hxB, hxe⟩⟩⟩
  have card_quot (X W : Subgroup G) :
      Nat.card (X.map e.toMonoidHom ⧸ (W.map e.toMonoidHom).subgroupOf (X.map e.toMonoidHom)) =
        Nat.card (X ⧸ W.subgroupOf X) := by
    refine Nat.card_congr <| Equiv.symm <| Equiv.ofBijective
      (Quotient.lift (fun x : X ↦ QuotientGroup.mk ⟨e x.1, Subgroup.mem_map_of_mem _ x.2⟩)
        fun x y h ↦ QuotientGroup.eq.mpr ?_)
      ⟨fun q₁ q₂ h ↦ ?_, fun q ↦ ?_⟩
    · have hmem : x⁻¹ * y ∈ W.subgroupOf X :=
        QuotientGroup.leftRel_apply.mp (h : QuotientGroup.leftRel (W.subgroupOf X) x y)
      refine ⟨(x⁻¹ * y).1, hmem, ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulEquiv.coe_toMonoidHom, map_mul, map_inv]
      rfl
    · induction q₁ using QuotientGroup.induction_on with | _ x =>
      induction q₂ using QuotientGroup.induction_on with | _ y =>
      obtain ⟨z, hzW, hze⟩ := QuotientGroup.eq.mp h
      apply QuotientGroup.eq.mpr
      have hze' : e z = (e x.1)⁻¹ * e y.1 := by
        simpa only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv,
          MulEquiv.coe_toMonoidHom] using hze
      have hz_eq : z = x.1⁻¹ * y.1 := e.injective (by simpa [map_mul, map_inv] using hze')
      change (x⁻¹ * y).1 ∈ W
      rw [Subgroup.coe_mul, Subgroup.coe_inv, ← hz_eq]
      exact hzW
    · induction q using QuotientGroup.induction_on with | _ y =>
      obtain ⟨x, hx, hxe⟩ := y.2
      refine ⟨QuotientGroup.mk ⟨x, hx⟩, QuotientGroup.eq.mpr ⟨1, W.one_mem, ?_⟩⟩
      simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, map_one]
      have hxe' : e x = y.1 := hxe
      rw [hxe', inv_mul_cancel]
  rw [commensIndex, commensIndex, h_inf, card_quot A (A ⊓ B), card_quot B (A ⊓ B)]

lemma maxCompactSubgroup_map_conj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (g₀ : G) (Z : Subgroup G) :
    maxCompactSubgroup (Z.map (MulAut.conj g₀).toMonoidHom) =
      (maxCompactSubgroup Z).map (MulAut.conj g₀).toMonoidHom := by
  have h_cont (x : G) : Continuous (fun y : G ↦ MulAut.conj x y) :=
    (continuous_const.mul continuous_id).mul continuous_const
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun V hV ↦ iSup_le fun hC ↦ ?_
    let V' : Subgroup G := V.map (MulAut.conj g₀⁻¹).toMonoidHom
    have hV'_le : V' ≤ Z := fun x ⟨y, hy, hye⟩ ↦ by
      obtain ⟨z, hz, hze⟩ := hV hy
      rw [← hze] at hye
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hye
      have hxz : z = x := by rw [← hye]; group
      exact hxz ▸ hz
    have hV'_cpt : IsCompact (V' : Set G) := by
      have himg : (V' : Set G) = (fun y ↦ MulAut.conj g₀⁻¹ y) '' (V : Set G) := by
        ext x; simp [V']
      rw [himg]; exact hC.image (h_cont g₀⁻¹)
    have hle : V' ≤ maxCompactSubgroup Z := le_iSup₂_of_le V' hV'_le (le_iSup_of_le hV'_cpt le_rfl)
    intro y hy
    refine ⟨MulAut.conj g₀⁻¹ y, hle ⟨y, hy, rfl⟩, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  · intro y ⟨x, hx, hxy⟩
    have hx_mem : x ∈ maxCompactSubgroup Z := hx
    have h_le : (maxCompactSubgroup Z).map (MulAut.conj g₀).toMonoidHom ≤
        maxCompactSubgroup (Z.map (MulAut.conj g₀).toMonoidHom) := by
      refine Subgroup.map_le_iff_le_comap.mpr (iSup₂_le fun U hU ↦ iSup_le fun hC ↦ ?_)
      let U' : Subgroup G := U.map (MulAut.conj g₀).toMonoidHom
      have hU'_le : U' ≤ Z.map (MulAut.conj g₀).toMonoidHom := Subgroup.map_mono hU
      have hU'_cpt : IsCompact (U' : Set G) := by
        have himg : (U' : Set G) = (fun y ↦ MulAut.conj g₀ y) '' (U : Set G) := by
          ext z; simp [U']
        rw [himg]; exact hC.image (h_cont g₀)
      have hU'_max : U' ≤ maxCompactSubgroup (Z.map (MulAut.conj g₀).toMonoidHom) :=
        le_iSup₂_of_le U' hU'_le (le_iSup_of_le hU'_cpt le_rfl)
      exact Subgroup.map_le_iff_le_comap.mp hU'_max
    exact h_le ⟨x, hx_mem, hxy⟩

lemma conj_orbital_equiv {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Z Z' K : Subgroup G) (g₀ : G) (hZ' : Z' = Z.map (MulAut.conj g₀⁻¹).toMonoidHom)
    (hZ_comm : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a)
    (val : G → ℂ)
    (hval : ∀ z ∈ Z, ∀ k ∈ K, ∀ g, val (z * g * k) = val g) :
    ∃ eQ : DoubleCoset.Quotient (Z' : Set _) (K : Set _) ≃ DoubleCoset.Quotient (Z : Set _) (K : Set _),
      ∀ q,
        commensIndex (maxCompactSubgroup Z') (Z' ⊓ K.map (MulAut.conj q.out).toMonoidHom) *
          val (g₀ * q.out) =
        commensIndex (maxCompactSubgroup Z) (Z ⊓ K.map (MulAut.conj (eQ q).out).toMonoidHom) *
          val (eQ q).out := by
  subst hZ'
  let eQ : DoubleCoset.Quotient ((Z.map (MulAut.conj g₀⁻¹).toMonoidHom : Subgroup G) : Set G) (K : Set G) ≃
      DoubleCoset.Quotient (Z : Set G) (K : Set G) :=
    Equiv.ofBijective
      (Quotient.lift (fun x ↦ DoubleCoset.mk Z K (g₀ * x)) fun a b hab ↦
        DoubleCoset.eq.mpr <| by
          obtain ⟨z', hz', k, hk, hba⟩ := DoubleCoset.rel_iff.mp hab
          obtain ⟨z, hz, rfl⟩ := hz'
          refine ⟨z, hz, k, hk, ?_⟩
          simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hba
          calc g₀ * b = g₀ * ((g₀⁻¹ * z * g₀) * a * k) := by rw [hba]
            _ = z * (g₀ * a) * k := by group)
      ⟨fun q₁ q₂ h ↦ by
        induction q₁ using Quotient.inductionOn' with | _ a =>
        induction q₂ using Quotient.inductionOn' with | _ b =>
        change DoubleCoset.mk Z K (g₀ * a) = DoubleCoset.mk Z K (g₀ * b) at h
        obtain ⟨z, hz, k, hk, heq⟩ := DoubleCoset.eq.mp h
        apply DoubleCoset.eq.mpr
        refine ⟨MulAut.conj g₀⁻¹ z, Subgroup.mem_map_of_mem _ hz, k, hk, ?_⟩
        simp only [MulAut.conj_apply, inv_inv]
        calc b = g₀⁻¹ * (g₀ * b) := by group
          _ = g₀⁻¹ * (z * (g₀ * a) * k) := by rw [heq]
          _ = g₀⁻¹ * z * g₀ * a * k := by group,
      fun q ↦ by
        induction q using Quotient.inductionOn' with | _ b =>
        refine ⟨DoubleCoset.mk (Z.map (MulAut.conj g₀⁻¹).toMonoidHom) K (g₀⁻¹ * b), ?_⟩
        change DoubleCoset.mk Z K (g₀ * (g₀⁻¹ * b)) = DoubleCoset.mk Z K b
        exact DoubleCoset.eq.mpr ⟨1, Z.one_mem, 1, K.one_mem, by group⟩⟩
  refine ⟨eQ, fun q ↦ ?_⟩
  have h_mk : eQ q = DoubleCoset.mk Z K (g₀ * q.out) := by
    have hq : DoubleCoset.mk (Z.map (MulAut.conj g₀⁻¹).toMonoidHom) K q.out = q := Quotient.out_eq q
    conv_lhs => rw [← hq]
    rfl
  have h_dc : DoubleCoset.mk Z K (eQ q).out = DoubleCoset.mk Z K (g₀ * q.out) := by
    have heq : DoubleCoset.mk Z K (eQ q).out = eQ q := Quotient.out_eq (eQ q)
    exact heq.trans h_mk
  obtain ⟨z, hz, k, hk, h_out⟩ := DoubleCoset.eq.mp h_dc
  have h_val : val (g₀ * q.out) = val (eQ q).out := by
    rw [h_out, hval z hz k hk]
  have h_idx : commensIndex (maxCompactSubgroup (Z.map (MulAut.conj g₀⁻¹).toMonoidHom))
      (Z.map (MulAut.conj g₀⁻¹).toMonoidHom ⊓ K.map (MulAut.conj q.out).toMonoidHom) =
      commensIndex (maxCompactSubgroup Z)
      (Z ⊓ K.map (MulAut.conj (eQ q).out).toMonoidHom) := by
    have h_max : maxCompactSubgroup (Z.map (MulAut.conj g₀⁻¹).toMonoidHom) =
        (maxCompactSubgroup Z).map (MulAut.conj g₀⁻¹).toMonoidHom :=
      maxCompactSubgroup_map_conj g₀⁻¹ Z
    have h_stab : Z.map (MulAut.conj g₀⁻¹).toMonoidHom ⊓ K.map (MulAut.conj q.out).toMonoidHom =
        (Z ⊓ K.map (MulAut.conj (eQ q).out).toMonoidHom).map
          (MulAut.conj g₀⁻¹).toMonoidHom := by
      ext x
      simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        inv_inv]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, ⟨k', hk', hke⟩⟩
        refine ⟨y, ⟨hy, ⟨k * k' * k⁻¹, K.mul_mem (K.mul_mem hk hk') (K.inv_mem hk), ?_⟩⟩, rfl⟩
        have hyz : z⁻¹ * y * z = y := by
          calc z⁻¹ * y * z = z⁻¹ * (y * z) := by rw [mul_assoc]
            _ = z⁻¹ * (z * y) := by rw [hZ_comm z hz y hy]
            _ = y := by group
        have h_out' : (eQ q).out = z⁻¹ * (g₀ * q.out) * k⁻¹ := by rw [h_out]; group
        have h_eq : y = g₀ * q.out * k' * q.out⁻¹ * g₀⁻¹ := by
          calc y = g₀ * (g₀⁻¹ * y * g₀) * g₀⁻¹ := by group
            _ = g₀ * (q.out * k' * q.out⁻¹) * g₀⁻¹ := by rw [← hke]
            _ = g₀ * q.out * k' * q.out⁻¹ * g₀⁻¹ := by group
        rw [h_out']
        calc (z⁻¹ * (g₀ * q.out) * k⁻¹) * (k * k' * k⁻¹) * (z⁻¹ * (g₀ * q.out) * k⁻¹)⁻¹
            = z⁻¹ * (g₀ * q.out * k' * q.out⁻¹ * g₀⁻¹) * z := by group
          _ = z⁻¹ * y * z := by rw [← h_eq]
          _ = y := hyz
      · rintro ⟨y, ⟨hy, ⟨k', hk', hke⟩⟩, rfl⟩
        refine ⟨⟨y, hy, rfl⟩, ⟨k⁻¹ * k' * k, K.mul_mem (K.mul_mem (K.inv_mem hk) hk') hk, ?_⟩⟩
        have hyz : z * y * z⁻¹ = y := by rw [hZ_comm z hz y hy]; group
        calc q.out * (k⁻¹ * k' * k) * q.out⁻¹
            = g₀⁻¹ * ((g₀ * q.out) * (k⁻¹ * k' * k) * (g₀ * q.out)⁻¹) * g₀ := by group
          _ = g₀⁻¹ * ((z * (eQ q).out * k) * (k⁻¹ * k' * k) * (z * (eQ q).out * k)⁻¹) * g₀ := by
              rw [h_out]
          _ = g₀⁻¹ * (z * ((eQ q).out * k' * (eQ q).out⁻¹) * z⁻¹) * g₀ := by group
          _ = g₀⁻¹ * (z * y * z⁻¹) * g₀ := by rw [hke]
          _ = g₀⁻¹ * y * g₀ := by rw [hyz]
    rw [h_max, h_stab, commensIndex_map_mulEquiv (MulAut.conj g₀⁻¹)]
  rw [h_val, h_idx]

lemma conj_orbital_eq {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Z Z' K : Subgroup G) (g₀ : G) (hZ' : Z' = Z.map (MulAut.conj g₀⁻¹).toMonoidHom)
    (hZ_comm : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a)
    (val : G → ℂ)
    (hval : ∀ z ∈ Z, ∀ k ∈ K, ∀ g, val (z * g * k) = val g) :
    (∑' q : DoubleCoset.Quotient (Z' : Set _) (K : Set _),
      commensIndex (maxCompactSubgroup Z') (Z' ⊓ K.map (MulAut.conj q.out).toMonoidHom) *
      val (g₀ * q.out)) =
    (∑' q : DoubleCoset.Quotient (Z : Set _) (K : Set _),
      commensIndex (maxCompactSubgroup Z) (Z ⊓ K.map (MulAut.conj q.out).toMonoidHom) *
      val q.out) := by
  obtain ⟨eQ, hterm⟩ := conj_orbital_equiv Z Z' K g₀ hZ' hZ_comm val hval
  rw [← Equiv.tsum_eq eQ]
  exact tsum_congr hterm

end Unfolding

end Lib.HilbertGalois.QBCI
