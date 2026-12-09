module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalMatch
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnram
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnramMax
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Topology.Algebra.Group.Basic
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Unramified inert local twisted orbital singleton

* `doubleCoset_twisted_inert_mem_localIntGL_iff_eq_one`: at an inert unramified place
  (`w.q = v.q ^ 2`, `γ ∈ K_w`, `δ ∈ K_v`, `v(2) = 1`, `v(Δ(δ)) = 1`),
  `q⁻¹ γ σ(q) ∈ K_w ↔ q ∈ Z_γ · K_w`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- At an inert unramified place (`w.q = v.q ^ 2`, `γ ∈ K_w`, `δ ∈ K_v`, `v(2) = 1`, `v(Δ(δ)) = 1`),
`q⁻¹ γ σ(q) ∈ K_w` iff `q ∈ Z_γ · K_w`. -/
theorem doubleCoset_twisted_inert_mem_localIntGL_iff_eq_one
    {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    {γ : GL (Fin 2) (New.LocField w)} {δ : GL (Fin 2) (New.LocField (w.below F))}
    (hγK : γ ∈ New.localIntGL (Fin 2) w) (hδK : δ ∈ New.localIntGL (Fin 2) (w.below F))
    (h2v : Valued.v (2 : New.LocField (w.below F)) = 1)
    (hΔ : Valued.v (δ.1.trace ^ 2 - 4 * (δ.det : New.LocField (w.below F))) = 1)
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (q : GL (Fin 2) (New.LocField w)) :
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let Z_γ : Subgroup (GL (Fin 2) (New.LocField w)) :=
      { carrier := {g | g * γ * (σ_loc g)⁻¹ = γ}, one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change (a * b) * γ * (σ_loc (a * b))⁻¹ = γ
          rw [map_mul, mul_inv_rev]
          calc a * b * γ * ((σ_loc b)⁻¹ * (σ_loc a)⁻¹)
              = a * (b * γ * (σ_loc b)⁻¹) * (σ_loc a)⁻¹ := by group
            _ = a * γ * (σ_loc a)⁻¹ := by rw [hb]
            _ = γ := ha
        inv_mem' := fun {a} ha ↦ by
          change a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = γ
          calc a⁻¹ * γ * (σ_loc a⁻¹)⁻¹ = a⁻¹ * (a * γ * (σ_loc a)⁻¹) * σ_loc a := by
                rw [map_inv, inv_inv, ha]
            _ = γ := by group }
    q⁻¹ * γ * σ_loc q ∈ K_w ↔
      DoubleCoset.mk Z_γ K_w q = DoubleCoset.mk Z_γ K_w 1 := by
  intro σ_loc K_w Z_γ
  let v := w.below F; let K_v := New.localIntGL (Fin 2) v
  let incl := Matrix.GeneralLinearGroup.map (n := Fin 2)
    (New.locMap (algebraMap F (quadExtField F d)) (u := v) (w := w) rfl)
  have hreg : δ.1.trace ^ 2 ≠ 4 * (δ.det : New.LocField v) := fun heq ↦ by
    rw [heq, sub_self, map_zero] at hΔ; exact zero_ne_one hΔ
  have hσK : ∀ k ∈ K_w, σ_loc k ∈ K_w := fun k hk ↦ (mem_localIntGL_iff_det_factor w _).mpr
    ⟨fun i j ↦ by
      change Valued.v (New.locMap _ hwσ (k.1 i j)) ≤ 1
      rw [QBCI.v_locSigma F hwσ]; exact ((mem_localIntGL_iff_det_factor w k).mp hk).1 i j, by
      rw [Matrix.GeneralLinearGroup.map_det, Units.coe_map]
      change Valued.v (New.locMap _ hwσ (k.det : New.LocField w)) = 1
      rw [QBCI.v_locSigma F hwσ]; exact ((mem_localIntGL_iff_det_factor w k).mp hk).2⟩
  constructor
  · intro hqK
    by_contra hne
    have hmatch := (local_twisted_orbital_inert_and_ramified F d hd hd8 h2 hσ w hwσ γ δ hreg hnorm 0).1 hinert
    have hO1 : (∑' r : DoubleCoset.Quotient (Subgroup.centralizer {δ} : Set _) (K_v : Set _),
        commensIndex (maxCompactSubgroup (Subgroup.centralizer {δ}))
          (Subgroup.centralizer {δ} ⊓ K_v.map (MulAut.conj r.out).toMonoidHom) *
        localConvPow v K_v (localInertBaseFn v) 0 (r.out⁻¹ * δ * r.out)) = 1 :=
      localOrbital_unramified_eq_one v hδK h2v hΔ
    have hTO1 : (∑' r : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj r.out).toMonoidHom) *
        localSphericalUnit w (r.out⁻¹ * γ * σ_loc r.out)) = 1 := by
      have h1 := hmatch.trans hO1
      simp only [localConvPow] at h1
      exact h1
    let term (r : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _)) : ℂ :=
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj r.out).toMonoidHom) *
        localSphericalUnit w (r.out⁻¹ * γ * σ_loc r.out)
    have hsumm : Summable term := by
      by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at hTO1; norm_num at hTO1
    have hsumm_re : Summable (fun r ↦ (term r).re) := Complex.reCLM.summable hsumm
    have htsum_re : (∑' r, (term r).re) = 1 := by
      have h1 := Complex.reCLM.map_tsum hsumm
      rw [hTO1] at h1
      simpa using h1.symm
    have hnonneg (r) : 0 ≤ (term r).re := by
      dsimp only [term, localSphericalUnit, commensIndex]
      split_ifs
      · rw [mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          Complex.ofReal_re]
        positivity
      · simp
    have hZ_closed : IsClosed (Z_γ : Set (GL (Fin 2) (New.LocField w))) := by
      have hcont_σ : Continuous σ_loc := by
        have hv : Continuous (fun g : GL (Fin 2) (New.LocField w) ↦
            (g.1 : Fin 2 → Fin 2 → New.LocField w)) := Units.continuous_val
        have hmat : Continuous (fun g : GL (Fin 2) (New.LocField w) ↦
            g.1.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)) :=
          continuous_matrix fun i j ↦
            (New.continuous_locMap _ hwσ).comp ((continuous_apply j).comp ((continuous_apply i).comp hv))
        exact Units.continuous_iff.mpr ⟨hmat, by
          have : (fun g : GL (Fin 2) (New.LocField w) ↦ ((σ_loc g)⁻¹).1) =
              fun g ↦ (g⁻¹).1.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) :=
            funext fun g ↦ by rw [← map_inv]; rfl
          rw [this]; exact hmat.comp continuous_inv⟩
      have hcont : Continuous (fun g : GL (Fin 2) (New.LocField w) ↦ g * γ * (σ_loc g)⁻¹) :=
        (continuous_id.mul continuous_const).mul hcont_σ.inv
      exact isClosed_singleton.preimage hcont
    have hM_eq : maxCompactSubgroup Z_γ = Z_γ ⊓ K_w := by
      have hZ_le_cent : Z_γ ≤ Subgroup.centralizer {incl δ} := fun g hg x hx ↦ by
        rw [Set.mem_singleton_iff.mp hx]
        have hg1 : g * γ = γ * σ_loc g := eq_mul_of_mul_inv_eq hg
        have hσg1 : σ_loc g * σ_loc γ = σ_loc γ * g := by
          have := congrArg σ_loc hg1
          have hinvol : σ_loc (σ_loc g) = g := Units.ext (Matrix.ext fun i j ↦
            QBCI.locSigma_involutive F hσ hwσ (g.1 i j))
          rw [map_mul, map_mul, hinvol] at this; exact this
        have h1 : g * incl δ = incl δ * g := by
          rw [hnorm, ← mul_assoc, hg1, mul_assoc, hσg1, ← mul_assoc]
        exact h1.symm
      have hδwK : incl δ ∈ K_w := (mem_localIntGL_iff_det_factor w _).mpr ⟨fun i j ↦ by
        change Valued.v (New.locMap _ rfl (δ.1 i j)) ≤ 1
        rw [QBCI.v_locIncl_inert F hd h2 hσ hwσ hinert]
        exact ((mem_localIntGL_iff_det_factor v δ).mp hδK).1 i j, by
        rw [Matrix.GeneralLinearGroup.map_det, Units.coe_map]
        change Valued.v (New.locMap _ rfl (δ.det : New.LocField v)) = 1
        rw [QBCI.v_locIncl_inert F hd h2 hσ hwσ hinert]
        exact ((mem_localIntGL_iff_det_factor v δ).mp hδK).2⟩
      have h2w : Valued.v (2 : New.LocField w) = 1 := by
        rw [← map_ofNat (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl) 2,
          QBCI.v_locIncl_inert F hd h2 hσ hwσ hinert, h2v]
      have hΔw : Valued.v ((incl δ).1.trace ^ 2 - 4 * ((incl δ).det : New.LocField w)) = 1 := by
        have hmap : (incl δ).1.trace ^ 2 - 4 * ((incl δ).det : New.LocField w) =
            New.locMap (algebraMap F (quadExtField F d)) rfl
              (δ.1.trace ^ 2 - 4 * (δ.det : New.LocField v)) := by
          simp only [incl, Matrix.trace_fin_two, Matrix.GeneralLinearGroup.map_det,
            map_add, map_sub, map_pow, map_mul, map_ofNat, Units.coe_map, MonoidHom.coe_ofClass,
            Matrix.GeneralLinearGroup.map_apply]
        rw [hmap, QBCI.v_locIncl_inert F hd h2 hσ hwσ hinert, hΔ]
      refine le_antisymm ?_ (le_iSup_of_le (Z_γ ⊓ K_w) (le_iSup_of_le inf_le_left
        (le_iSup_of_le ((New.isCompact_localIntGL w).inter_left hZ_closed) le_rfl)))
      rw [maxCompactSubgroup, iSup_le_iff]; intro U
      rw [iSup_le_iff]; intro hUZ
      rw [iSup_le_iff]; intro hUcpt g hg
      have hU_le : U ≤ maxCompactSubgroup (Subgroup.centralizer {incl δ}) :=
        le_iSup_of_le U (le_iSup_of_le (hUZ.trans hZ_le_cent) (le_iSup_of_le hUcpt le_rfl))
      have hgM : g ∈ maxCompactSubgroup (Subgroup.centralizer {incl δ}) := hU_le hg
      rw [maxCompactSubgroup_centralizer_eq_inf_localIntGL w hδwK h2w hΔw] at hgM
      exact ⟨hUZ hg, hgM.2⟩
    have hpos_of_mem (r : DoubleCoset.Quotient (Z_γ : Set (GL (Fin 2) (New.LocField w)))
        (K_w : Set (GL (Fin 2) (New.LocField w))))
        (hr : r.out⁻¹ * γ * σ_loc r.out ∈ K_w) : 1 ≤ (term r).re := by
      let U := Z_γ ⊓ K_w.map (MulAut.conj r.out).toMonoidHom
      have hKw_conj : IsCompact ((K_w.map (MulAut.conj r.out).toMonoidHom : Subgroup _) :
          Set (GL (Fin 2) (New.LocField w))) := by
        rw [Subgroup.coe_map]
        exact (New.isCompact_localIntGL w).image
          ((continuous_const.mul continuous_id).mul continuous_const)
      have hU_cpt : IsCompact (U : Set (GL (Fin 2) (New.LocField w))) :=
        hKw_conj.inter_left hZ_closed
      have hU_le : U ≤ maxCompactSubgroup Z_γ :=
        le_iSup_of_le U (le_iSup_of_le inf_le_left (le_iSup_of_le hU_cpt le_rfl))
      have hM_cpt : IsCompact ((maxCompactSubgroup Z_γ : Subgroup _) : Set (GL (Fin 2) (New.LocField w))) := by
        rw [hM_eq]; exact (New.isCompact_localIntGL w).inter_left hZ_closed
      have hU_open : IsOpen (U.subgroupOf (maxCompactSubgroup Z_γ) : Set (maxCompactSubgroup Z_γ)) := by
        have hK_open : IsOpen (K_w.map (MulAut.conj r.out).toMonoidHom : Set (GL (Fin 2) (New.LocField w))) := by
          have : (K_w.map (MulAut.conj r.out).toMonoidHom : Set _) =
              (fun g ↦ r.out⁻¹ * g * r.out) ⁻¹' (K_w : Set _) := by
            ext g; simp only [SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
              MulAut.conj_apply, Set.mem_preimage]
            exact ⟨fun ⟨k, hk, hkg⟩ ↦ by rw [← hkg]; simpa [mul_assoc] using hk,
              fun h ↦ ⟨_, h, by group⟩⟩
          rw [this]; exact (New.isOpen_localIntGL w).preimage
            ((continuous_const.mul continuous_id).mul continuous_const)
        have hsub : (U.subgroupOf (maxCompactSubgroup Z_γ) : Set (maxCompactSubgroup Z_γ)) =
            Subtype.val ⁻¹' (K_w.map (MulAut.conj r.out).toMonoidHom : Set _) := by
          ext ⟨x, hx⟩; simp only [SetLike.mem_coe, Subgroup.mem_subgroupOf, Set.mem_preimage, U,
            Subgroup.mem_inf]
          have hxZ : x ∈ Z_γ := by rw [hM_eq] at hx; exact hx.1
          simp [hxZ]
        rw [hsub]; exact hK_open.preimage continuous_subtypeVal
      have hfin : Finite (maxCompactSubgroup Z_γ ⧸ U.subgroupOf (maxCompactSubgroup Z_γ)) := by
        have _ : CompactSpace (maxCompactSubgroup Z_γ) := isCompact_iff_compactSpace.mp hM_cpt
        have _ : DiscreteTopology (maxCompactSubgroup Z_γ ⧸ U.subgroupOf (maxCompactSubgroup Z_γ)) :=
          QuotientGroup.discreteTopology hU_open
        exact Set.finite_univ_iff.mp
          ((isCompact_univ.image QuotientGroup.continuous_mk).finite_of_discrete.subset (fun x _ ↦
            by obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x; exact ⟨y, trivial, rfl⟩))
      have hcard_pos : 1 ≤ Nat.card (maxCompactSubgroup Z_γ ⧸ U.subgroupOf (maxCompactSubgroup Z_γ)) :=
        Nat.card_pos
      have hci : commensIndex (maxCompactSubgroup Z_γ) U =
          (Nat.card (maxCompactSubgroup Z_γ ⧸ U.subgroupOf (maxCompactSubgroup Z_γ)) : ℂ) := by
        simp only [commensIndex, inf_eq_right.mpr hU_le, Subgroup.subgroupOf_self]
        have _ : Subsingleton (U ⧸ (⊤ : Subgroup U)) := ⟨fun a b ↦ by
          induction a using Quotient.inductionOn' with | h _ =>
          induction b using Quotient.inductionOn' with | h _ =>
          exact QuotientGroup.eq.mpr trivial⟩
        have h1 : Nat.card (U ⧸ (⊤ : Subgroup U)) = 1 :=
          Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
        rw [h1, Nat.cast_one, div_one]
      dsimp only [term]; rw [hci, localSphericalUnit, ite_eq_left_iff.mpr fun h ↦ absurd hr h, mul_one,
        Complex.natCast_re]
      exact_mod_cast hcard_pos
    let q₀ : DoubleCoset.Quotient (Z_γ : Set (GL (Fin 2) (New.LocField w)))
        (K_w : Set (GL (Fin 2) (New.LocField w))) :=
      DoubleCoset.mk Z_γ K_w (1 : GL (Fin 2) (New.LocField w))
    let q₁ : DoubleCoset.Quotient (Z_γ : Set (GL (Fin 2) (New.LocField w)))
        (K_w : Set (GL (Fin 2) (New.LocField w))) :=
      DoubleCoset.mk Z_γ K_w q
    have hq0_mem : q₀.out⁻¹ * γ * σ_loc q₀.out ∈ K_w := by
      obtain ⟨z, hz, k, hk, hq0⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' q₀).symm
      have hz' : z⁻¹ * γ * σ_loc z = γ := by
        calc z⁻¹ * γ * σ_loc z = z⁻¹ * (z * γ * (σ_loc z)⁻¹) * σ_loc z := by rw [(hz : z * γ * (σ_loc z)⁻¹ = γ)]
          _ = γ := by group
      rw [hq0, mul_one, map_mul, show (z * k)⁻¹ * γ * (σ_loc z * σ_loc k) =
          k⁻¹ * (z⁻¹ * γ * σ_loc z) * σ_loc k by group, hz']
      exact K_w.mul_mem (K_w.mul_mem (K_w.inv_mem hk) hγK) (hσK k hk)
    have hq1_mem : q₁.out⁻¹ * γ * σ_loc q₁.out ∈ K_w := by
      obtain ⟨z, hz, k, hk, hq1⟩ := DoubleCoset.eq.mp (DoubleCoset.out_eq' q₁).symm
      have hz' : z⁻¹ * γ * σ_loc z = γ := by
        calc z⁻¹ * γ * σ_loc z = z⁻¹ * (z * γ * (σ_loc z)⁻¹) * σ_loc z := by rw [(hz : z * γ * (σ_loc z)⁻¹ = γ)]
          _ = γ := by group
      rw [hq1, map_mul, map_mul, show (z * q * k)⁻¹ * γ * (σ_loc z * σ_loc q * σ_loc k) =
          k⁻¹ * (q⁻¹ * (z⁻¹ * γ * σ_loc z) * σ_loc q) * σ_loc k by group, hz']
      exact K_w.mul_mem (K_w.mul_mem (K_w.inv_mem hk) hqK) (hσK k hk)
    have hq_ne : q₀ ≠ q₁ := fun h ↦ hne h.symm
    have hle := hsumm_re.sum_le_tsum ({q₀, q₁} : Finset _) (fun r _ ↦ hnonneg r)
    rw [Finset.sum_pair hq_ne, htsum_re] at hle
    linarith [hpos_of_mem q₀ hq0_mem, hpos_of_mem q₁ hq1_mem]
  · intro heq
    obtain ⟨z, hz, k, hk, hq⟩ := DoubleCoset.eq.mp heq.symm
    have hz' : z⁻¹ * γ * σ_loc z = γ := by
      calc z⁻¹ * γ * σ_loc z = z⁻¹ * (z * γ * (σ_loc z)⁻¹) * σ_loc z := by rw [(hz : z * γ * (σ_loc z)⁻¹ = γ)]
        _ = γ := by group
    rw [hq, mul_one, map_mul, show (z * k)⁻¹ * γ * (σ_loc z * σ_loc k) =
        k⁻¹ * (z⁻¹ * γ * σ_loc z) * σ_loc k by group, hz']
    exact K_w.mul_mem (K_w.mul_mem (K_w.inv_mem hk) hγK) (hσK k hk)

end Lib.HilbertGalois
