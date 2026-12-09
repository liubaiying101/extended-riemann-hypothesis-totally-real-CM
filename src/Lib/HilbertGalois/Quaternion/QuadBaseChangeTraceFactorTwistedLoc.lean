module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP02
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeSplitMatchP04Aux
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalTorus
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalWrap
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnramInert
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeSplitMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnramMax
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Local twisted torus package (split and non-split)

* `splitTwistedZ`, `splitTwistedZEquiv`, `maxCompactSubgroup_splitTwistedZ_eq_map`,
  `isCompact_maxCompactSubgroup_splitTwistedZ`, `inf_conj_le_maxCompactSubgroup_splitTwistedZ`,
  `finite_maxCompactSubgroup_splitTwistedZ_quot`, `maxCompactSubgroup_splitTwistedZ_le_unram`.
* `nonSplitTwistedZ`, `nonSplitTwistedZ_eq_map`, `maxCompactSubgroup_nonSplitTwistedZ_eq_inf`,
  `isCompact_maxCompactSubgroup_nonSplitTwistedZ`,
  `inf_conj_le_maxCompactSubgroup_nonSplitTwistedZ`,
  `finite_maxCompactSubgroup_nonSplitTwistedZ_quot`,
  `maxCompactSubgroup_nonSplitTwistedZ_le_unram`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

private lemma inf_conj_le_maxCompactSubgroup_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] {Z K : Subgroup G} (hZ : IsClosed (Z : Set G))
    (hKcpt : IsCompact (K : Set G)) (g : G) :
    Z ⊓ K.map (MulAut.conj g).toMonoidHom ≤ maxCompactSubgroup Z := by
  have hKconj : IsCompact ((K.map (MulAut.conj g).toMonoidHom : Subgroup _) : Set G) := by
    rw [Subgroup.coe_map]
    exact hKcpt.image ((continuous_const.mul continuous_id).mul continuous_const)
  exact QBCS.le_maxCompactSubgroup inf_le_left (hKconj.inter_left hZ)

private lemma finite_quot_of_compact_open_conj {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] {Z M K : Subgroup G} (hMZ : M ≤ Z)
    (hMcpt : IsCompact (M : Set G)) (hKopen : IsOpen (K : Set G)) (g : G) :
    Finite (↥M ⧸ (Z ⊓ K.map (MulAut.conj g).toMonoidHom).subgroupOf M) := by
  let Kconj := K.map (MulAut.conj g).toMonoidHom
  have hKg_open : IsOpen (Kconj : Set G) := by
    have heq : (Kconj : Set G) = (fun y ↦ g⁻¹ * y * g) ⁻¹' (K : Set G) := by
      ext y; simp only [Kconj, SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, Set.mem_preimage]
      exact ⟨fun ⟨k, hk, h⟩ ↦ by rw [← h]; group; exact hk, fun hk ↦ ⟨g⁻¹ * y * g, hk, by group⟩⟩
    rw [heq]; exact hKopen.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hHM_open : IsOpen (((Z ⊓ Kconj).subgroupOf M : Subgroup M) : Set M) := by
    have heq : (((Z ⊓ Kconj).subgroupOf M : Subgroup M) : Set M) =
        Subtype.val ⁻¹' (Kconj : Set G) := by
      ext m; exact ⟨fun hm ↦ hm.2, fun hm ↦ ⟨hMZ m.2, hm⟩⟩
    rw [heq]; exact hKg_open.preimage continuous_subtypeVal
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp hMcpt
  let _ : DiscreteTopology (M ⧸ (Z ⊓ Kconj).subgroupOf M) :=
    QuotientGroup.discreteTopology hHM_open
  exact finite_of_compact_of_discrete

section SplitTwistedTorus

variable (F : Type) [Field F] [NumberField F]

/-- Local twisted stabilizer `{(p₁, p₂) | p₁ γ₁ p₂⁻¹ = γ₁ ∧ p₂ γ₂ p₁⁻¹ = γ₂}` at a split place. -/
def splitTwistedZ {v : New.FinPlace F} (γ₁ γ₂ : GL (Fin 2) (New.LocField v)) :
    Subgroup (GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v)) where
  carrier := {p | p.1 * γ₁ * p.2⁻¹ = γ₁ ∧ p.2 * γ₂ * p.1⁻¹ = γ₂}
  one_mem' := by simp
  mul_mem' := splitStab_mul
  inv_mem' := splitStab_inv

/-- Ambient embedding `t ↦ (t, γ₁⁻¹ * t * γ₁)` from `GL₂(F_v)` into `GL₂(F_v) × GL₂(F_v)`. -/
def splitTwistedZEmb {v : New.FinPlace F} (γ₁ : GL (Fin 2) (New.LocField v)) :
    GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v) :=
  MonoidHom.prod (MonoidHom.id _) (MulAut.conj γ₁⁻¹).toMonoidHom

/-- Group isomorphism `Z_{γ₁ * γ₂} ≃* splitTwistedZ F γ₁ γ₂` via `t ↦ (t, γ₁⁻¹ * t * γ₁)`. -/
def splitTwistedZEquiv {v : New.FinPlace F} (γ₁ γ₂ : GL (Fin 2) (New.LocField v)) :
    Subgroup.centralizer {γ₁ * γ₂} ≃* splitTwistedZ F γ₁ γ₂ where
  toFun t := ⟨(t.1, γ₁⁻¹ * t.1 * γ₁), QBCS.splitOrb_iota_mem F γ₁ γ₂ t.2⟩
  invFun p := ⟨p.1.1, (QBCS.splitOrb_pi_mem F γ₁ γ₂ p.2).1⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (QBCS.splitOrb_pi_mem F γ₁ γ₂ p.2).2
  map_mul' a b := Subtype.ext (Prod.ext rfl (by
    change γ₁⁻¹ * (a.1 * b.1) * γ₁ = (γ₁⁻¹ * a.1 * γ₁) * (γ₁⁻¹ * b.1 * γ₁); group))

lemma continuous_splitTwistedZEquiv {v : New.FinPlace F} (γ₁ γ₂ : GL (Fin 2) (New.LocField v)) :
    Continuous (splitTwistedZEquiv F γ₁ γ₂) :=
  Continuous.subtype_mk
    (continuous_subtypeVal.prodMk
      ((continuous_const.mul continuous_subtypeVal).mul continuous_const)) _

lemma continuous_splitTwistedZEquiv_symm {v : New.FinPlace F}
    (γ₁ γ₂ : GL (Fin 2) (New.LocField v)) :
    Continuous (splitTwistedZEquiv F γ₁ γ₂).symm :=
  Continuous.subtype_mk (continuous_fst.comp continuous_subtypeVal) _

lemma isClosed_splitTwistedZ {v : New.FinPlace F} (γ₁ γ₂ : GL (Fin 2) (New.LocField v)) :
    IsClosed (splitTwistedZ F γ₁ γ₂ :
      Set (GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v))) := by
  have heq : (splitTwistedZ F γ₁ γ₂ : Set _) =
      ((fun p : GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v) ↦ p.1 * γ₁ * p.2⁻¹) ⁻¹' {γ₁}) ∩
      ((fun p : GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v) ↦ p.2 * γ₂ * p.1⁻¹) ⁻¹' {γ₂}) := rfl
  rw [heq]
  exact (isClosed_singleton.preimage ((continuous_fst.mul continuous_const).mul continuous_snd.inv)).inter
    (isClosed_singleton.preimage ((continuous_snd.mul continuous_const).mul continuous_fst.inv))

theorem maxCompactSubgroup_splitTwistedZ_eq_map {v : New.FinPlace F}
    (γ₁ γ₂ : GL (Fin 2) (New.LocField v)) :
    maxCompactSubgroup (splitTwistedZ F γ₁ γ₂) =
      (maxCompactSubgroup (Subgroup.centralizer {γ₁ * γ₂})).map (splitTwistedZEmb F γ₁) := by
  symm
  exact QBCS.maxCompactSubgroup_map_eq (splitTwistedZEmb F γ₁) (MonoidHom.fst _ _)
    (continuous_id.prodMk ((continuous_const.mul continuous_id).mul continuous_const))
    continuous_fst
    (Subgroup.centralizer {γ₁ * γ₂}) (splitTwistedZ F γ₁ γ₂)
    (fun _ ht ↦ ⟨QBCS.splitOrb_iota_mem F γ₁ γ₂ ht, rfl⟩)
    (fun _ hp ↦ QBCS.splitOrb_pi_mem F γ₁ γ₂ hp)

theorem isCompact_maxCompactSubgroup_splitTwistedZ {v : New.FinPlace F}
    (γ₁ γ₂ : GL (Fin 2) (New.LocField v))
    (hreg : ((γ₁ * γ₂ : GL (Fin 2) (New.LocField v)) :
      Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠ 4 * ((γ₁ * γ₂).det : New.LocField v)) :
    IsCompact (maxCompactSubgroup (splitTwistedZ F γ₁ γ₂) :
      Set (GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v))) := by
  rw [maxCompactSubgroup_splitTwistedZ_eq_map, Subgroup.coe_map]
  exact (isCompact_maxCompactSubgroup_centralizer v hreg).image
    (continuous_id.prodMk ((continuous_const.mul continuous_id).mul continuous_const))

theorem inf_conj_le_maxCompactSubgroup_splitTwistedZ {v : New.FinPlace F}
    (γ₁ γ₂ : GL (Fin 2) (New.LocField v))
    {K₁ K₂ : Subgroup (GL (Fin 2) (New.LocField v))}
    (hK₁ : IsCompact (K₁ : Set (GL (Fin 2) (New.LocField v))))
    (hK₂ : IsCompact (K₂ : Set (GL (Fin 2) (New.LocField v))))
    (g : GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v)) :
    splitTwistedZ F γ₁ γ₂ ⊓ (K₁.prod K₂).map (MulAut.conj g).toMonoidHom ≤
      maxCompactSubgroup (splitTwistedZ F γ₁ γ₂) :=
  inf_conj_le_maxCompactSubgroup_of_isClosed (isClosed_splitTwistedZ F γ₁ γ₂)
    (by rw [Subgroup.coe_prod]; exact hK₁.prod hK₂) g

theorem finite_maxCompactSubgroup_splitTwistedZ_quot {v : New.FinPlace F}
    (γ₁ γ₂ : GL (Fin 2) (New.LocField v))
    (hreg : ((γ₁ * γ₂ : GL (Fin 2) (New.LocField v)) :
      Matrix (Fin 2) (Fin 2) (New.LocField v)).trace ^ 2 ≠ 4 * ((γ₁ * γ₂).det : New.LocField v))
    {K₁ K₂ : Subgroup (GL (Fin 2) (New.LocField v))}
    (hK₁_open : IsOpen (K₁ : Set (GL (Fin 2) (New.LocField v))))
    (hK₂_open : IsOpen (K₂ : Set (GL (Fin 2) (New.LocField v))))
    (g : GL (Fin 2) (New.LocField v) × GL (Fin 2) (New.LocField v)) :
    Finite (↥(maxCompactSubgroup (splitTwistedZ F γ₁ γ₂)) ⧸
      (splitTwistedZ F γ₁ γ₂ ⊓ (K₁.prod K₂).map (MulAut.conj g).toMonoidHom).subgroupOf
        (maxCompactSubgroup (splitTwistedZ F γ₁ γ₂))) :=
  finite_quot_of_compact_open_conj (QBCS.maxCompactSubgroup_le _)
    (isCompact_maxCompactSubgroup_splitTwistedZ F γ₁ γ₂ hreg) (hK₁_open.prod hK₂_open) g

theorem maxCompactSubgroup_splitTwistedZ_eq_unram {v : New.FinPlace F}
    {γ₁ γ₂ δ : GL (Fin 2) (New.LocField v)}
    (hγ₁K : γ₁ ∈ New.localIntGL (Fin 2) v) (hγ₂K : γ₂ ∈ New.localIntGL (Fin 2) v)
    (h12 : γ₁ * γ₂ = δ)
    (h2v : Valued.v (2 : New.LocField v) = 1)
    (hΔ : Valued.v (δ.1.trace ^ 2 - 4 * (δ.det : New.LocField v)) = 1) :
    maxCompactSubgroup (splitTwistedZ F γ₁ γ₂) =
      splitTwistedZ F γ₁ γ₂ ⊓ (New.localIntGL (Fin 2) v).prod (New.localIntGL (Fin 2) v) := by
  let K_v := New.localIntGL (Fin 2) v
  have hδK : δ ∈ K_v := h12 ▸ K_v.mul_mem hγ₁K hγ₂K
  refine le_antisymm ?_ ?_
  · rw [maxCompactSubgroup_splitTwistedZ_eq_map, h12,
      maxCompactSubgroup_centralizer_eq_inf_localIntGL v hδK h2v hΔ]
    rintro p ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · exact QBCS.splitOrb_iota_mem F γ₁ γ₂ (h12 ▸ ht.1)
    · exact ⟨ht.2, K_v.mul_mem (K_v.mul_mem (K_v.inv_mem hγ₁K) ht.2) hγ₁K⟩
  · exact (inf_conj_le_maxCompactSubgroup_splitTwistedZ F γ₁ γ₂
      (New.isCompact_localIntGL v) (New.isCompact_localIntGL v) 1).trans_eq' (by
      congr 1; ext x; simp)

theorem maxCompactSubgroup_splitTwistedZ_le_unram {v : New.FinPlace F}
    {γ₁ γ₂ δ : GL (Fin 2) (New.LocField v)}
    (hγ₁K : γ₁ ∈ New.localIntGL (Fin 2) v) (hγ₂K : γ₂ ∈ New.localIntGL (Fin 2) v)
    (h12 : γ₁ * γ₂ = δ) (h2v : Valued.v (2 : New.LocField v) = 1)
    (hΔ : Valued.v (δ.1.trace ^ 2 - 4 * (δ.det : New.LocField v)) = 1) :
    maxCompactSubgroup (splitTwistedZ F γ₁ γ₂) ≤
      splitTwistedZ F γ₁ γ₂ ⊓ (New.localIntGL (Fin 2) v).prod (New.localIntGL (Fin 2) v) :=
  (maxCompactSubgroup_splitTwistedZ_eq_unram F hγ₁K hγ₂K h12 h2v hΔ).le

end SplitTwistedTorus

section NonSplitTwistedTorus

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Local twisted stabilizer `{g | g γ σ_loc(g)⁻¹ = γ}` at a non-split place `w`. -/
def nonSplitTwistedZ {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField w)) : Subgroup (GL (Fin 2) (New.LocField w)) where
  carrier := {g | g * γ * (Matrix.GeneralLinearGroup.map
    (New.locMap (quadExtGalAut F d).toRingHom hwσ) g)⁻¹ = γ}
  one_mem' := by simp
  mul_mem' := nonSplitStab_mul
  inv_mem' := nonSplitStab_inv

private lemma continuous_locSigma_gl {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w) :
    Continuous (Matrix.GeneralLinearGroup.map (n := Fin 2)
      (New.locMap (quadExtGalAut F d).toRingHom hwσ)) := by
  let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
  have hv : Continuous (fun g : GL (Fin 2) (New.LocField w) ↦
      (g.1 : Fin 2 → Fin 2 → New.LocField w)) := Units.continuous_val
  have hmat : Continuous (fun g : GL (Fin 2) (New.LocField w) ↦ g.1.map σ) :=
    continuous_matrix fun i j ↦
      (New.continuous_locMap _ hwσ).comp ((continuous_apply j).comp ((continuous_apply i).comp hv))
  exact Units.continuous_iff.mpr ⟨hmat, by
    have : (fun g : GL (Fin 2) (New.LocField w) ↦ ((Matrix.GeneralLinearGroup.map σ g)⁻¹).1) =
        fun g ↦ (g⁻¹).1.map σ := funext fun g ↦ by rw [← map_inv]; rfl
    rw [this]; exact hmat.comp continuous_inv⟩

lemma isClosed_nonSplitTwistedZ {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField w)) :
    IsClosed (nonSplitTwistedZ F hwσ γ : Set (GL (Fin 2) (New.LocField w))) := by
  have hcont : Continuous (fun g : GL (Fin 2) (New.LocField w) ↦
      g * γ * (Matrix.GeneralLinearGroup.map
        (New.locMap (quadExtGalAut F d).toRingHom hwσ) g)⁻¹) :=
    (continuous_id.mul continuous_const).mul (continuous_locSigma_gl F hwσ).inv
  exact isClosed_singleton.preimage hcont

lemma nonSplitTwistedZ_le_centralizer {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {γ : GL (Fin 2) (New.LocField w)} {δ : GL (Fin 2) (New.LocField (w.below F))}
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) :
    nonSplitTwistedZ F hwσ γ ≤ Subgroup.centralizer
      {Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ} := by
  let σ_loc := Matrix.GeneralLinearGroup.map (n := Fin 2)
    (New.locMap (quadExtGalAut F d).toRingHom hwσ)
  intro g hg x hx
  rw [Set.mem_singleton_iff.mp hx]
  have hg1 : g * γ = γ * σ_loc g := eq_mul_of_mul_inv_eq hg
  have hσg1 : σ_loc g * σ_loc γ = σ_loc γ * g := by
    have h1 := congrArg σ_loc hg1
    have hinvol : σ_loc (σ_loc g) = g :=
      Units.ext (Matrix.ext fun i j ↦ QBCI.locSigma_involutive F hσ hwσ (g.1 i j))
    rwa [map_mul, map_mul, hinvol] at h1
  have h1 : g * Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ * g := by
    rw [hnorm, ← mul_assoc, hg1, mul_assoc, hσg1, ← mul_assoc]
  exact h1.symm

theorem nonSplitTwistedZ_eq_map {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)} (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠ 4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) :
    nonSplitTwistedZ F hwσ γ = (Subgroup.centralizer {δ}).map
      (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl)) :=
  QBCI.Z_gamma_eq_map F hd h2 hσ hwσ γ δ hreg hnorm

private lemma reg_incl_of_reg {d : ℕ} {w : New.FinPlace (quadExtField F d)}
    {δ : GL (Fin 2) (New.LocField (w.below F))}
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠ 4 * (δ.det : New.LocField (w.below F))) :
    let inclδ := Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl) δ
    inclδ.1.trace ^ 2 ≠ 4 * (inclδ.det : New.LocField w) := by
  intro inclδ heq
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  apply hreg; apply ι.injective
  have htr : inclδ.1.trace = ι δ.1.trace := by simp [inclδ, ι, Matrix.trace, Fin.sum_univ_two]
  have hdet : (inclδ.det : New.LocField w) = ι (δ.det : New.LocField (w.below F)) := (RingHom.map_det ι δ.1).symm
  rw [map_pow, map_mul, map_ofNat, ← htr, ← hdet]; exact heq

theorem maxCompactSubgroup_nonSplitTwistedZ_eq_inf {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)} (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {γ : GL (Fin 2) (New.LocField w)} {δ : GL (Fin 2) (New.LocField (w.below F))}
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠ 4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) :
    let inclδ := Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ
    maxCompactSubgroup (nonSplitTwistedZ F hwσ γ) =
      nonSplitTwistedZ F hwσ γ ⊓ maxCompactSubgroup (Subgroup.centralizer {inclδ}) := by
  intro inclδ
  have hle := nonSplitTwistedZ_le_centralizer F hσ hwσ hnorm
  have hMcpt : IsCompact (maxCompactSubgroup (Subgroup.centralizer {inclδ}) : Set (GL (Fin 2) (New.LocField w))) :=
    isCompact_maxCompactSubgroup_centralizer w (reg_incl_of_reg F hreg)
  refine le_antisymm ?_ (QBCS.le_maxCompactSubgroup inf_le_left
    (hMcpt.inter_left (isClosed_nonSplitTwistedZ F hwσ γ)))
  refine iSup₂_le fun U hUZ ↦ iSup_le fun hUcpt ↦ ?_
  exact le_inf hUZ (QBCS.le_maxCompactSubgroup (hUZ.trans hle) hUcpt)

theorem isCompact_maxCompactSubgroup_nonSplitTwistedZ {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)} (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {γ : GL (Fin 2) (New.LocField w)} {δ : GL (Fin 2) (New.LocField (w.below F))}
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠ 4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) :
    IsCompact (maxCompactSubgroup (nonSplitTwistedZ F hwσ γ) : Set (GL (Fin 2) (New.LocField w))) := by
  rw [maxCompactSubgroup_nonSplitTwistedZ_eq_inf F hσ hwσ hreg hnorm]
  exact (isCompact_maxCompactSubgroup_centralizer w (reg_incl_of_reg F hreg)).inter_left
    (isClosed_nonSplitTwistedZ F hwσ γ)

theorem inf_conj_le_maxCompactSubgroup_nonSplitTwistedZ {d : ℕ}
    {w : New.FinPlace (quadExtField F d)} (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (γ : GL (Fin 2) (New.LocField w)) {K_w : Subgroup (GL (Fin 2) (New.LocField w))}
    (hKcpt : IsCompact (K_w : Set (GL (Fin 2) (New.LocField w)))) (g : GL (Fin 2) (New.LocField w)) :
    nonSplitTwistedZ F hwσ γ ⊓ K_w.map (MulAut.conj g).toMonoidHom ≤
      maxCompactSubgroup (nonSplitTwistedZ F hwσ γ) :=
  inf_conj_le_maxCompactSubgroup_of_isClosed (isClosed_nonSplitTwistedZ F hwσ γ) hKcpt g

theorem finite_maxCompactSubgroup_nonSplitTwistedZ_quot {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)} (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    {γ : GL (Fin 2) (New.LocField w)} {δ : GL (Fin 2) (New.LocField (w.below F))}
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠ 4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    {K_w : Subgroup (GL (Fin 2) (New.LocField w))} (hKopen : IsOpen (K_w : Set (GL (Fin 2) (New.LocField w))))
    (g : GL (Fin 2) (New.LocField w)) :
    Finite (↥(maxCompactSubgroup (nonSplitTwistedZ F hwσ γ)) ⧸
      (nonSplitTwistedZ F hwσ γ ⊓ K_w.map (MulAut.conj g).toMonoidHom).subgroupOf
        (maxCompactSubgroup (nonSplitTwistedZ F hwσ γ))) :=
  finite_quot_of_compact_open_conj (QBCS.maxCompactSubgroup_le _)
    (isCompact_maxCompactSubgroup_nonSplitTwistedZ F hσ hwσ hreg hnorm) hKopen g

theorem maxCompactSubgroup_nonSplitTwistedZ_eq_unram {d : ℕ} (hd : d.Prime)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)} (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    {γ : GL (Fin 2) (New.LocField w)} {δ : GL (Fin 2) (New.LocField (w.below F))}
    (hδK : δ ∈ New.localIntGL (Fin 2) (w.below F)) (h2v : Valued.v (2 : New.LocField (w.below F)) = 1)
    (hΔ : Valued.v (δ.1.trace ^ 2 - 4 * (δ.det : New.LocField (w.below F))) = 1)
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) :
    maxCompactSubgroup (nonSplitTwistedZ F hwσ γ) = nonSplitTwistedZ F hwσ γ ⊓ New.localIntGL (Fin 2) w := by
  let inclδ := Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ
  have hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)) := fun heq ↦ by
    rw [heq, sub_self, map_zero] at hΔ; exact zero_ne_one hΔ
  have hδwK : inclδ ∈ New.localIntGL (Fin 2) w := (mem_localIntGL_iff_det_factor w _).mpr
    ⟨fun i j ↦ by
      change Valued.v (New.locMap _ rfl (δ.1 i j)) ≤ 1
      rw [QBCI.v_locIncl_inert F hd h2 hσ hwσ hinert]
      exact ((mem_localIntGL_iff_det_factor (w.below F) δ).mp hδK).1 i j, by
      rw [Matrix.GeneralLinearGroup.map_det, Units.coe_map]
      change Valued.v (New.locMap _ rfl (δ.det : New.LocField (w.below F))) = 1
      rw [QBCI.v_locIncl_inert F hd h2 hσ hwσ hinert]
      exact ((mem_localIntGL_iff_det_factor (w.below F) δ).mp hδK).2⟩
  have h2w : Valued.v (2 : New.LocField w) = 1 := by
    rw [← map_ofNat (New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl) 2,
      QBCI.v_locIncl_inert F hd h2 hσ hwσ hinert, h2v]
  have hΔw : Valued.v (inclδ.1.trace ^ 2 - 4 * (inclδ.det : New.LocField w)) = 1 := by
    have hmap : inclδ.1.trace ^ 2 - 4 * (inclδ.det : New.LocField w) =
        New.locMap (algebraMap F (quadExtField F d)) rfl
          (δ.1.trace ^ 2 - 4 * (δ.det : New.LocField (w.below F))) := by
      simp only [inclδ, Matrix.trace_fin_two, Matrix.GeneralLinearGroup.map_det, map_add, map_sub,
        map_pow, map_mul, map_ofNat, Units.coe_map, MonoidHom.coe_ofClass,
        Matrix.GeneralLinearGroup.map_apply]
    rw [hmap, QBCI.v_locIncl_inert F hd h2 hσ hwσ hinert, hΔ]
  rw [maxCompactSubgroup_nonSplitTwistedZ_eq_inf F hσ hwσ hreg hnorm,
    maxCompactSubgroup_centralizer_eq_inf_localIntGL w hδwK h2w hΔw, ← inf_assoc,
    inf_of_le_left (nonSplitTwistedZ_le_centralizer F hσ hwσ hnorm)]

theorem maxCompactSubgroup_nonSplitTwistedZ_le_unram {d : ℕ} (hd : d.Prime)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)} (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    {γ : GL (Fin 2) (New.LocField w)} {δ : GL (Fin 2) (New.LocField (w.below F))}
    (hδK : δ ∈ New.localIntGL (Fin 2) (w.below F)) (h2v : Valued.v (2 : New.LocField (w.below F)) = 1)
    (hΔ : Valued.v (δ.1.trace ^ 2 - 4 * (δ.det : New.LocField (w.below F))) = 1)
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ) :
    maxCompactSubgroup (nonSplitTwistedZ F hwσ γ) ≤ nonSplitTwistedZ F hwσ γ ⊓ New.localIntGL (Fin 2) w :=
  (maxCompactSubgroup_nonSplitTwistedZ_eq_unram F hd h2 hσ hwσ hinert hδK h2v hΔ hnorm).le

end NonSplitTwistedTorus

end Lib.HilbertGalois
