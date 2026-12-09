module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP11
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP10
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP18
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentitySplit

lemma split_w_orbital_side {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (m : ℕ) (γ : GL (Fin 2) (New.LocField w))
    (δ g₀ : GL (Fin 2) (New.LocField (w.below F)))
    (αu βu : (New.LocField (w.below F))ˣ) (γ₁ γ₂ : (New.LocField w)ˣ) (a₀ b₀ : ℤ)
    (hne : αu.1 ≠ βu.1)
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (hγ'_eq : (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl) g₀)⁻¹ *
      γ * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl) g₀ =
      diagGL2 γ₁ γ₂)
    (hvγ₁ : Valued.v γ₁.1 = WithZero.exp (-a₀))
    (hvγ₂ : Valued.v γ₂.1 = WithZero.exp (-b₀))
    (hsum : a₀ + b₀ = (m : ℤ))
    (hγ₁_norm : γ₁ * Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom γ₁ =
      Units.map (New.locMap (algebraMap F (quadExtField F d)) rfl).toMonoidHom αu)
    (hγ₂_norm : γ₂ * Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom γ₂ =
      Units.map (New.locMap (algebraMap F (quadExtField F d)) rfl).toMonoidHom βu) :
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let Z_γ := twistedCent σ_loc γ
    Summable (fun q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _) ↦
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ * σ_loc q.out)) ∧
    (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ * σ_loc q.out)) =
      if min a₀ b₀ < 0 then 0 else ((w.below F).q : ℂ) ^ (-(Valued.v (αu.1 - βu.1)).log).natAbs := by
  intro σ_loc K_w Z_γ
  let v := w.below F
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  let ι_GL : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let γ' : GL (Fin 2) (New.LocField w) := (ι_GL g₀)⁻¹ * γ * ι_GL g₀
  let Z_γ' := twistedCent σ_loc γ'
  have hZγ'_eq : Z_γ' = (diagSubgroup (New.LocField v)).map ι_GL := by
    change twistedCent σ_loc γ' = _
    rw [show γ' = diagGL2 γ₁ γ₂ from hγ'_eq]
    exact twistedCent_diagGL2 hd h2 hσ hwσ (fun h ↦ hne (congrArg Units.val h)) hγ₁_norm hγ₂_norm
  let ϖ_v := New.uniformizer v
  let ϖ_w : (New.LocField w)ˣ := Units.map ι.toMonoidHom ϖ_v
  have hϖ_v : Valued.v ϖ_v.1 = WithZero.exp (-1) := New.v_uniformizer v
  have hϖ_w : Valued.v ϖ_w.1 = WithZero.exp (-1) := by
    change Valued.v (ι ϖ_v.1) = _
    rw [v_locIncl_inert F hd h2 hσ hwσ hinert, hϖ_v]
  let U_w := Z_γ' ⊓ K_w
  let Λ_w : Subgroup (GL (Fin 2) (New.LocField w)) := diagLattice ϖ_w
  have hZγ'_closed : IsClosed (Z_γ' : Set (GL (Fin 2) (New.LocField w))) :=
    isClosed_twistedCent_GL2 hwσ γ'
  have h_U_w_max : IsCompact (U_w : Set (GL (Fin 2) (New.LocField w))) ∧
      ∀ V : Subgroup (GL (Fin 2) (New.LocField w)),
        V ≤ Z_γ' → IsCompact (V : Set (GL (Fin 2) (New.LocField w))) → V ≤ U_w := by
    refine ⟨(New.isCompact_localIntGL (n := Fin 2) w).of_isClosed_subset
      (hZγ'_closed.inter (New.isCompact_localIntGL (n := Fin 2) w).isClosed) Set.inter_subset_right, ?_⟩
    intro V hVZ hVcpt
    have hVZ_diag : V ≤ diagSubgroup (New.LocField w) := by
      intro x hx
      have hmx : x ∈ Z_γ' := hVZ hx
      rw [hZγ'_eq, Subgroup.mem_map] at hmx
      obtain ⟨y, hy, rfl⟩ := hmx
      rw [diagSubgroup_eq_range] at hy ⊢
      obtain ⟨a, b, rfl⟩ := hy
      exact ⟨_, _, map_diagGL2 ι a b⟩
    have hV_int := (diag_maxCompact_aux w).2 V hVZ_diag hVcpt
    exact fun x hx ↦ ⟨hVZ hx, (hV_int hx).2⟩
  have hZγ'_comm : ∀ a ∈ Z_γ', ∀ b ∈ Z_γ', a * b = b * a := by
    intro a ha b hb
    rw [hZγ'_eq, Subgroup.mem_map] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    rw [← map_mul, ← map_mul, diagSubgroup_comm a' ha' b' hb']
  have hΛw_le : Λ_w ≤ Z_γ' := by
    rintro _ ⟨a, b, rfl⟩
    rw [hZγ'_eq]
    refine ⟨diagGL2 (ϖ_v ^ a) (ϖ_v ^ b), (diagSubgroup_eq_range _).mpr ⟨_, _, rfl⟩, ?_⟩
    rw [show ι_GL (diagGL2 _ _) = Matrix.GeneralLinearGroup.map ι (diagGL2 _ _) from rfl,
      map_diagGL2, map_zpow, map_zpow]
  have hΛwU : ∀ z ∈ Z_γ', ∃ l ∈ Λ_w, ∃ u ∈ U_w, z = l * u := by
    intro z hz
    rw [hZγ'_eq, Subgroup.mem_map] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    obtain ⟨l', ⟨a, b, rfl⟩, u', hu', rfl⟩ := diagLattice_mul_U v ϖ_v hϖ_v z' hz'
    refine ⟨diagGL2 (ϖ_w ^ a) (ϖ_w ^ b), ⟨a, b, rfl⟩, ι_GL u', ⟨?_, ?_⟩, ?_⟩
    · rw [hZγ'_eq]; exact Subgroup.mem_map_of_mem _ hu'.1
    · change ι_GL u' ∈ New.localIntGL (Fin 2) w
      rw [mem_intGL_iff_det_fin2]
      have hu'K := (mem_intGL_iff_det_fin2 v u').mp hu'.2
      refine ⟨fun i j ↦ ?_, ?_⟩
      · change Valued.v (ι (u'.1 i j)) ≤ 1
        rw [v_locIncl_inert F hd h2 hσ hwσ hinert]; exact hu'K.1 i j
      · have hd1 : (ι_GL u').1.det = ι u'.1.det := by simp [ι_GL, Matrix.det_fin_two]
        rw [hd1, v_locIncl_inert F hd h2 hσ hwσ hinert]; exact hu'K.2
    · rw [map_mul, show ι_GL (diagGL2 (ϖ_v ^ a) (ϖ_v ^ b)) =
        Matrix.GeneralLinearGroup.map ι (diagGL2 (ϖ_v ^ a) (ϖ_v ^ b)) from rfl,
        map_diagGL2, map_zpow, map_zpow]
  have hΛwU_disj : ∀ x, x ∈ Λ_w → x ∈ U_w → x = 1 := by
    rintro x ⟨a, b, rfl⟩ hxU
    let x' := diagGL2 (ϖ_v ^ a) (ϖ_v ^ b)
    have hιx' : ι_GL x' = diagGL2 (ϖ_w ^ a) (ϖ_w ^ b) := by
      rw [show ι_GL x' = Matrix.GeneralLinearGroup.map ι x' from rfl,
        map_diagGL2, map_zpow, map_zpow]
    have hx'diag : x' ∈ diagSubgroup (New.LocField v) :=
      diagLattice_le_diagSubgroup ϖ_v ⟨a, b, rfl⟩
    have hx'K : x' ∈ New.localIntGL (Fin 2) v := by
      have hxK := (mem_intGL_iff_det_fin2 w (diagGL2 (ϖ_w ^ a) (ϖ_w ^ b))).mp hxU.2
      rw [mem_intGL_iff_det_fin2]
      refine ⟨fun i j ↦ ?_, ?_⟩
      · have h := hxK.1 i j
        rw [← hιx'] at h
        change Valued.v (ι (x'.1 i j)) ≤ 1 at h
        rwa [v_locIncl_inert F hd h2 hσ hwσ hinert] at h
      · have h := hxK.2
        rw [← hιx'] at h
        have hd1 : (ι_GL x').1.det = ι x'.1.det := by simp [ι_GL, Matrix.det_fin_two]
        rwa [hd1, v_locIncl_inert F hd h2 hσ hwσ hinert] at h
    have h1 := diagLattice_disj_U v ϖ_v hϖ_v x' ⟨a, b, rfl⟩ ⟨hx'diag, hx'K⟩
    rw [← hιx', h1, map_one]
  let f_w (g : GL (Fin 2) (New.LocField w)) : ℂ := I_fn w m (g⁻¹ * γ' * σ_loc g)
  have hf_w_inv : ∀ a b : GL (Fin 2) (New.LocField w),
      DoubleCoset.mk Z_γ' K_w a = DoubleCoset.mk Z_γ' K_w b → f_w a = f_w b := by
    intro a b hab
    obtain ⟨z, hz, k, hk, rfl⟩ := DoubleCoset.eq.mp hab
    have hz' : z * γ' * (σ_loc z)⁻¹ = γ' := hz
    have hσk : σ_loc k ∈ K_w := by
      have hk_int := (mem_intGL_iff_det_fin2 w k).mp hk
      rw [mem_intGL_iff_det_fin2]
      refine ⟨fun i j ↦ ?_, ?_⟩
      · change Valued.v (σ (k.1 i j)) ≤ 1
        rw [v_locSigma F hwσ]; exact hk_int.1 i j
      · have hdk : (σ_loc k).1.det = σ k.1.det := by simp [σ_loc, σ, Matrix.det_fin_two]
        rw [hdk, v_locSigma F hwσ]; exact hk_int.2
    have heq : (z * a * k)⁻¹ * γ' * σ_loc (z * a * k) =
        k⁻¹ * (a⁻¹ * γ' * σ_loc a) * σ_loc k := by
      rw [map_mul, map_mul]
      calc (z * a * k)⁻¹ * γ' * (σ_loc z * σ_loc a * σ_loc k)
          = k⁻¹ * a⁻¹ * (z⁻¹ * γ' * σ_loc z) * σ_loc a * σ_loc k := by simp only [mul_inv_rev, mul_assoc]
        _ = k⁻¹ * a⁻¹ * (z⁻¹ * (z * γ' * (σ_loc z)⁻¹) * σ_loc z) * σ_loc a * σ_loc k := by rw [hz']
        _ = k⁻¹ * (a⁻¹ * γ' * σ_loc a) * σ_loc k := by group
    dsimp only [f_w]
    rw [heq, I_fn_biInv w m (K_w.inv_mem hk) hσk]
  have h_TO_eval := split_TO_diag_eval hd h2 hσ hwσ hinert m αu βu γ₁ γ₂ a₀ b₀
    hne hvγ₁ hvγ₂ hsum hγ₁_norm hγ₂_norm
  have hfw_eq (x : DoubleCoset.Quotient (Λ_w : Set _) (K_w : Set _)) :
      f_w x.out = I_fn w m (x.out⁻¹ * diagGL2 γ₁ γ₂ * σ_loc x.out) := by
    dsimp only [f_w]; rw [show γ' = diagGL2 γ₁ γ₂ from hγ'_eq]
  have hΛw_fin : {x : DoubleCoset.Quotient (Λ_w : Set _) (K_w : Set _) | f_w x.out ≠ 0}.Finite := by
    have hset : {x : DoubleCoset.Quotient (Λ_w : Set _) (K_w : Set _) | f_w x.out ≠ 0} =
        {x : DoubleCoset.Quotient (diagLattice ϖ_w : Set _) (K_w : Set _) |
          I_fn w m (x.out⁻¹ * diagGL2 γ₁ γ₂ * σ_loc x.out) ≠ 0} := by
      ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hfw_eq x]
    rw [hset]; exact h_TO_eval.1
  have hw_sum : (∑' x : DoubleCoset.Quotient (Λ_w : Set _) (K_w : Set _), f_w x.out) =
      if min a₀ b₀ < 0 then 0 else (v.q : ℂ) ^ (-(Valued.v (αu.1 - βu.1)).log).natAbs :=
    (tsum_congr hfw_eq).trans h_TO_eval.2
  have hTO_eq : (∑' q : DoubleCoset.Quotient (Z_γ' : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ') (Z_γ' ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      f_w q.out) = ∑' x : DoubleCoset.Quotient (Λ_w : Set _) (K_w : Set _), f_w x.out :=
    tsum_doubleCoset_commensIndex_eq Z_γ' K_w U_w Λ_w hZγ'_comm hZγ'_closed
      inf_le_left h_U_w_max.1 h_U_w_max.2 hΛw_le hΛwU hΛwU_disj
      (New.isOpen_localIntGL (n := Fin 2) w) (New.isCompact_localIntGL (n := Fin 2) w)
      f_w hf_w_inv hΛw_fin
  have h_summ_w' : Summable (fun q : DoubleCoset.Quotient (Z_γ' : Set _) (K_w : Set _) ↦
      commensIndex (maxCompactSubgroup Z_γ') (Z_γ' ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ' * σ_loc q.out)) :=
    summable_of_doubleCoset_finite Z_γ' Λ_w K_w hΛw_le f_w hf_w_inv hΛw_fin
  refine ⟨conj_TO_summable F hd h2 hσ hwσ γ δ hreg hnorm g₀ (I_fn w m)
    (fun _ hu _ hk g ↦ I_fn_biInv w m hu hk g) h_summ_w', ?_⟩
  have h_eq_w : (∑' q : DoubleCoset.Quotient (Z_γ' : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ') (Z_γ' ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ' * σ_loc q.out)) =
      ∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
        commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
        I_fn w m (q.out⁻¹ * γ * σ_loc q.out) :=
    conj_TO_eq F hd h2 hσ hwσ γ δ hreg hnorm g₀ (I_fn w m)
      (fun _ hu _ hk g ↦ I_fn_biInv w m hu hk g)
  exact h_eq_w.symm.trans (hTO_eq.trans hw_sum)

lemma core_split {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (m : ℕ) (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (hsplit : ∃ α : New.LocField (w.below F),
      α ^ 2 - (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace * α +
        (δ.det : New.LocField (w.below F)) = 0) :
    let σ_loc := Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ)
    let K_w := New.localIntGL (Fin 2) w
    let K_v := New.localIntGL (Fin 2) (w.below F)
    let Z_γ := twistedCent σ_loc γ
    let Z_δ : Subgroup (GL (Fin 2) (New.LocField (w.below F))) := Subgroup.centralizer {δ}
    Summable (fun q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _) ↦
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ * σ_loc q.out)) ∧
    Summable (fun q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _) ↦
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      J_fn (w.below F) m (q.out⁻¹ * δ * q.out)) ∧
    (∑' q : DoubleCoset.Quotient (Z_γ : Set _) (K_w : Set _),
      commensIndex (maxCompactSubgroup Z_γ) (Z_γ ⊓ K_w.map (MulAut.conj q.out).toMonoidHom) *
      I_fn w m (q.out⁻¹ * γ * σ_loc q.out)) =
    (∑' q : DoubleCoset.Quotient (Z_δ : Set _) (K_v : Set _),
      commensIndex (maxCompactSubgroup Z_δ) (Z_δ ⊓ K_v.map (MulAut.conj q.out).toMonoidHom) *
      J_fn (w.below F) m (q.out⁻¹ * δ * q.out)) := by
  intro σ_loc K_w K_v Z_γ Z_δ
  let v := w.below F
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  let ι_GL : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  by_cases hdet_eq : Valued.v δ.1.det = WithZero.exp (-((2 * m : ℕ) : ℤ))
  swap
  · exact core_det_guard hd h2 hσ hwσ hinert m γ δ hnorm hdet_eq
  obtain ⟨α, hα⟩ := hsplit
  let β := (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace - α
  have htr : (δ : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace = α + β := by simp [β]
  have hdet : (δ.det : New.LocField v) = α * β := by
    dsimp only [β]
    linear_combination hα
  have hne : α ≠ β := fun heq ↦ hreg (by rw [htr, hdet, heq]; ring)
  obtain ⟨g₀, hg₀⟩ := norm_split_conj_diag δ hne htr hdet
  let αu : (New.LocField v)ˣ := Units.mk0 α (fun h0 ↦ by simp [h0] at hdet; exact δ.det.ne_zero hdet)
  let βu : (New.LocField v)ˣ := Units.mk0 β (fun h0 ↦ by simp [h0] at hdet; exact δ.det.ne_zero hdet)
  let δ' : GL (Fin 2) (New.LocField v) := g₀⁻¹ * δ * g₀
  let γ' : GL (Fin 2) (New.LocField w) := (ι_GL g₀)⁻¹ * γ * ι_GL g₀
  have hδ'_diag : δ' = diagGL2 αu βu := hg₀
  have hσ_g₀ : σ_loc (ι_GL g₀) = ι_GL g₀ := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    exact locSigma_comp_locIncl F hwσ (g₀.1 i j)
  have hnorm' : ι_GL δ' = γ' * σ_loc γ' := by
    have hσ_γ' : σ_loc γ' = (ι_GL g₀)⁻¹ * σ_loc γ * ι_GL g₀ := by
      dsimp only [γ']; rw [map_mul, map_mul, map_inv, hσ_g₀]
    dsimp only [δ']
    rw [map_mul, map_mul, map_inv, hnorm, hσ_γ']
    dsimp only [γ', σ_loc]
    group
  have h_inv_σ : ∀ x : GL (Fin 2) (New.LocField w), σ_loc (σ_loc x) = x := fun x ↦ by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    exact locSigma_involutive F hσ hwσ (x.1 i j)
  have hcomm_γ' : γ' * ι_GL δ' = ι_GL δ' * γ' := by
    have h1 : σ_loc (γ' * σ_loc γ') = σ_loc γ' * γ' := by rw [map_mul, h_inv_σ]
    have hσδ' : σ_loc (ι_GL δ') = ι_GL δ' := by
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      exact locSigma_comp_locIncl F hwσ (δ'.1 i j)
    rw [← hnorm'] at h1
    rw [hσδ'] at h1
    calc γ' * ι_GL δ' = γ' * (σ_loc γ' * γ') := by rw [← h1]
      _ = (γ' * σ_loc γ') * γ' := (mul_assoc _ _ _).symm
      _ = ι_GL δ' * γ' := by rw [← hnorm']
  have hne_w : Units.map ι.toMonoidHom αu ≠ Units.map ι.toMonoidHom βu := fun h ↦ hne <| by
    exact ι.injective (congrArg Units.val h)
  have hγ'_diag : γ' ∈ Subgroup.centralizer
      {diagGL2 (Units.map ι.toMonoidHom αu) (Units.map ι.toMonoidHom βu)} := by
    simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    rw [← map_diagGL2 ι αu βu, ← hδ'_diag]
    exact hcomm_γ'.symm
  rw [centralizer_diagGL2 hne_w, diagSubgroup_eq_range] at hγ'_diag
  obtain ⟨γ₁, γ₂, hγ'_eq⟩ := hγ'_diag
  have hγ₁_norm : γ₁ * Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom γ₁ =
      Units.map ι.toMonoidHom αu := by
    have h00 : (diagGL2 (Units.map ι.toMonoidHom αu) (Units.map ι.toMonoidHom βu)).1 0 0 =
        (diagGL2 γ₁ γ₂ * Matrix.GeneralLinearGroup.map σ (diagGL2 γ₁ γ₂)).1 0 0 := by
      rw [← map_diagGL2 ι αu βu, ← hδ'_diag, ← hγ'_eq]
      exact congrFun (congrFun (congrArg (fun x : GL (Fin 2) (New.LocField w) ↦ x.1) hnorm') 0) 0
    rw [map_diagGL2, diagGL2_mul] at h00
    simp only [diagGL2_val, Matrix.diagonal_apply_eq, Units.val_mul] at h00
    exact Units.ext h00.symm
  have hγ₂_norm : γ₂ * Units.map (New.locMap (quadExtGalAut F d).toRingHom hwσ).toMonoidHom γ₂ =
      Units.map ι.toMonoidHom βu := by
    have h11 : (diagGL2 (Units.map ι.toMonoidHom αu) (Units.map ι.toMonoidHom βu)).1 1 1 =
        (diagGL2 γ₁ γ₂ * Matrix.GeneralLinearGroup.map σ (diagGL2 γ₁ γ₂)).1 1 1 := by
      rw [← map_diagGL2 ι αu βu, ← hδ'_diag, ← hγ'_eq]
      exact congrFun (congrFun (congrArg (fun x : GL (Fin 2) (New.LocField w) ↦ x.1) hnorm') 1) 1
    rw [map_diagGL2, diagGL2_mul] at h11
    simp only [diagGL2_val, Matrix.diagonal_apply_eq, Units.val_mul] at h11
    exact Units.ext h11.symm
  have hva₁ : Valued.v γ₁.1 ≠ 0 := Valued.v.ne_zero_iff.mpr γ₁.ne_zero
  have hva₂ : Valued.v γ₂.1 ≠ 0 := Valued.v.ne_zero_iff.mpr γ₂.ne_zero
  obtain ⟨ea₁, hea₁⟩ := WithZero.ne_zero_iff_exists.mp hva₁
  obtain ⟨ea₂, hea₂⟩ := WithZero.ne_zero_iff_exists.mp hva₂
  let a₀ : ℤ := -Multiplicative.toAdd ea₁
  let b₀ : ℤ := -Multiplicative.toAdd ea₂
  have hvγ₁ : Valued.v γ₁.1 = WithZero.exp (-a₀) := by
    rw [← hea₁, show a₀ = -Multiplicative.toAdd ea₁ from rfl, neg_neg]; rfl
  have hvγ₂ : Valued.v γ₂.1 = WithZero.exp (-b₀) := by
    rw [← hea₂, show b₀ = -Multiplicative.toAdd ea₂ from rfl, neg_neg]; rfl
  have hvα : Valued.v αu.1 = WithZero.exp (-2 * a₀) := by
    have h1 := congrArg (fun x : (New.LocField w)ˣ ↦ Valued.v x.1) hγ₁_norm
    rw [Units.val_mul, map_mul] at h1
    change Valued.v γ₁.1 * Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ γ₁.1) =
      Valued.v (ι αu.1) at h1
    rw [v_locSigma F hwσ, show ι αu.1 = New.locMap (algebraMap F (quadExtField F d)) rfl αu.1 from rfl,
      v_locIncl_inert F hd h2 hσ hwσ hinert, hvγ₁, ← WithZero.exp_add] at h1
    rw [← h1]; congr 1; omega
  have hvβ : Valued.v βu.1 = WithZero.exp (-2 * b₀) := by
    have h1 := congrArg (fun x : (New.LocField w)ˣ ↦ Valued.v x.1) hγ₂_norm
    rw [Units.val_mul, map_mul] at h1
    change Valued.v γ₂.1 * Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ γ₂.1) =
      Valued.v (ι βu.1) at h1
    rw [v_locSigma F hwσ, show ι βu.1 = New.locMap (algebraMap F (quadExtField F d)) rfl βu.1 from rfl,
      v_locIncl_inert F hd h2 hσ hwσ hinert, hvγ₂, ← WithZero.exp_add] at h1
    rw [← h1]; congr 1; omega
  have ha₀b₀_sum : a₀ + b₀ = (m : ℤ) := by
    have hdet' : Valued.v αu.1 * Valued.v βu.1 = WithZero.exp (-((2 * m : ℕ) : ℤ)) := by
      change Valued.v α * Valued.v β = _
      rw [← map_mul, ← hdet, Matrix.GeneralLinearGroup.val_det_apply, hdet_eq]
    rw [hvα, hvβ, ← WithZero.exp_add, WithZero.exp_inj] at hdet'
    omega
  have h_v := split_v_orbital_side v m δ g₀ αu βu a₀ b₀ (fun h ↦ hne h) hreg hg₀ hvα hvβ
    ha₀b₀_sum (by change Valued.v (α * β) = _; rw [← hdet, Matrix.GeneralLinearGroup.val_det_apply, hdet_eq])
  have h_w := split_w_orbital_side hd h2 hσ hwσ hinert m γ δ g₀ αu βu γ₁ γ₂ a₀ b₀
    (fun h ↦ hne h) hreg hnorm hγ'_eq hvγ₁ hvγ₂ ha₀b₀_sum hγ₁_norm hγ₂_norm
  exact ⟨h_w.1, h_v.1, h_w.2.trans h_v.2.symm⟩

end CoreIdentitySplit

section CoreIdentityElliptic

lemma le_of_sq_le_withZero {a b : WithZero (Multiplicative ℤ)} (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  by_contra hgt
  rw [not_le] at hgt
  have hlt : b ^ 2 < a ^ 2 := by
    rw [sq, sq]
    exact mul_lt_mul_of_pos_right hgt (lt_of_le_of_lt zero_le hgt) |> fun h1 ↦
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hgt.le zero_le) h1
  exact absurd h (not_le.mpr hlt)

lemma sq_lt_sq_withZero {a b : WithZero (Multiplicative ℤ)} (h : a < b) :
    a ^ 2 < b ^ 2 := by
  rw [sq, sq]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.le zero_le)
    (mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h))

end CoreIdentityElliptic

end Lib.HilbertGalois.QBCI
