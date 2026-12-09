module

public import Lib.Adelic.Unitary.Defs
public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferLocal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Away-from-`v₀` product splitting and local-global open/compact helpers

Provides:
- `quatAwaySubgroup`, `quatProductEquiv` (topological `MulEquiv` `Dˣ(𝔸ᶠ) ≃* ker(evalAt v₀) × D_{v₀}ˣ`),
- `gl2AwaySubgroup`, `exists_awaySplitIso_ramAt_one` (for `D` split away from `v₀`),
- `exists_finset_singleGL_le_of_isOpen`, `exists_finset_evalAt_le_localIntGL_of_isCompact`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

/-- Subgroup of finite-adelic units of `D` equal to `1` at `v₀`. -/
def quatAwaySubgroup (D : QuatAlg F) (v₀ : New.FinPlace F) : Subgroup D.QuatAdelic :=
  (D.evalAt v₀).ker

/-- Subgroup of `GL₂(𝔸_F^f)` equal to `1` at `v₀`. -/
def gl2AwaySubgroup (v₀ : New.FinPlace F) : Subgroup (GL (Fin 2) (New.𝔸f F)) :=
  (Matrix.GeneralLinearGroup.map (New.evalAt (E := F) v₀)).ker

lemma quatAway_comm_singleQuatUnit {D : QuatAlg F} {v₀ : New.FinPlace F}
    {u : D.QuatAdelic} (hu : u ∈ quatAwaySubgroup D v₀) (x : (D.atFinPlace v₀)ˣ) :
    u * D.singleQuatUnit v₀ x = D.singleQuatUnit v₀ x * u := by
  have hev (w : New.FinPlace F) :
      D.evalAt w (u * D.singleQuatUnit v₀ x) = D.evalAt w (D.singleQuatUnit v₀ x * u) := by
    rw [map_mul, map_mul]
    by_cases hw : w = v₀
    · rw [hw]; have hu1 : D.evalAt v₀ u = 1 := hu; rw [hu1, one_mul, mul_one]
    · have hs1 : D.evalAt w (D.singleQuatUnit v₀ x) = 1 := by
        apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
        · change (1 + New.singleAdele v₀ _ : New.𝔸f F) w = 1; simp [New.singleAdele_of_ne hw]
        · change (New.singleAdele v₀ _ : New.𝔸f F) w = 0; simp [New.singleAdele_of_ne hw]
        · change (New.singleAdele v₀ _ : New.𝔸f F) w = 0; simp [New.singleAdele_of_ne hw]
        · change (New.singleAdele v₀ _ : New.𝔸f F) w = 0; simp [New.singleAdele_of_ne hw]
      rw [hs1, mul_one, one_mul]
  apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · ext1 w; exact congrArg QuaternionAlgebra.re (congrArg Units.val (hev w))
  · ext1 w; exact congrArg QuaternionAlgebra.imI (congrArg Units.val (hev w))
  · ext1 w; exact congrArg QuaternionAlgebra.imJ (congrArg Units.val (hev w))
  · ext1 w; exact congrArg QuaternionAlgebra.imK (congrArg Units.val (hev w))

lemma evalAt_singleQuatUnit_eq' (D : QuatAlg F) (v : New.FinPlace F) (x : (D.atFinPlace v)ˣ) :
    D.evalAt v (D.singleQuatUnit v x) = x :=
  Units.ext <| QuaternionAlgebra.ext
    (by change (1 + New.singleAdele v (x.val.re - 1)) v = _; simp)
    (by change (New.singleAdele v x.val.imI) v = _; simp)
    (by change (New.singleAdele v x.val.imJ) v = _; simp)
    (by change (New.singleAdele v x.val.imK) v = _; simp)

lemma evalAt_singleQuatUnit_ne'' (D : QuatAlg F) {v w : New.FinPlace F} (h : w ≠ v)
    (x : (D.atFinPlace v)ˣ) : D.evalAt w (D.singleQuatUnit v x) = 1 :=
  Units.ext <| QuaternionAlgebra.ext
    (by change (1 + New.singleAdele v (x.val.re - 1)) w = _; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v x.val.imI) w = _; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v x.val.imJ) w = _; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v x.val.imK) w = _; simp [New.singleAdele_of_ne h])

/-- Topological group isomorphism `Dˣ(𝔸ᶠ) ≃* quatAwaySubgroup D v₀ × D_{v₀}ˣ`. -/
def quatProductEquiv (D : QuatAlg F) (v₀ : New.FinPlace F) :
    D.QuatAdelic ≃* quatAwaySubgroup D v₀ × (D.atFinPlace v₀)ˣ where
  toFun g :=
    (⟨g * (D.singleQuatUnit v₀ (D.evalAt v₀ g))⁻¹, by
      change D.evalAt v₀ _ = 1
      simp [map_mul, map_inv, evalAt_singleQuatUnit_eq']⟩,
     D.evalAt v₀ g)
  invFun p := p.1.1 * D.singleQuatUnit v₀ p.2
  left_inv g := by simp
  right_inv p := Prod.ext (Subtype.ext <| by
    simp [map_mul, evalAt_singleQuatUnit_eq', show D.evalAt v₀ p.1.1 = 1 from p.1.2])
    (by simp [map_mul, evalAt_singleQuatUnit_eq', show D.evalAt v₀ p.1.1 = 1 from p.1.2])
  map_mul' g₁ g₂ := Prod.ext (Subtype.ext <| by
    simp only [map_mul, _root_.mul_inv_rev]
    have hc := quatAway_comm_singleQuatUnit
      (show g₂ * (D.singleQuatUnit v₀ (D.evalAt v₀ g₂))⁻¹ ∈ quatAwaySubgroup D v₀ by
        change D.evalAt v₀ _ = 1; simp [map_mul, map_inv, evalAt_singleQuatUnit_eq'])
      (D.evalAt v₀ g₁)⁻¹
    change g₁ * g₂ * ((D.singleQuatUnit v₀ (D.evalAt v₀ g₂))⁻¹ * (D.singleQuatUnit v₀ (D.evalAt v₀ g₁))⁻¹) =
      g₁ * (D.singleQuatUnit v₀ (D.evalAt v₀ g₁))⁻¹ * (g₂ * (D.singleQuatUnit v₀ (D.evalAt v₀ g₂))⁻¹)
    calc g₁ * g₂ * ((D.singleQuatUnit v₀ (D.evalAt v₀ g₂))⁻¹ * (D.singleQuatUnit v₀ (D.evalAt v₀ g₁))⁻¹)
        = g₁ * ((g₂ * (D.singleQuatUnit v₀ (D.evalAt v₀ g₂))⁻¹) * (D.singleQuatUnit v₀ (D.evalAt v₀ g₁))⁻¹) := by
          simp [mul_assoc]
      _ = g₁ * ((D.singleQuatUnit v₀ (D.evalAt v₀ g₁))⁻¹ * (g₂ * (D.singleQuatUnit v₀ (D.evalAt v₀ g₂))⁻¹)) :=
          congrArg (g₁ * ·) (by simpa only [map_inv] using hc)
      _ = _ := by simp [mul_assoc]) (map_mul _ _ _)

lemma isHomeomorph_quatProductEquiv (D : QuatAlg F) (v₀ : New.FinPlace F) :
    IsHomeomorph (quatProductEquiv D v₀) := by
  let _ := isTopologicalRing_adelicRing D
  let _ : TopologicalSpace (D.atFinPlace v₀) := instTopologicalSpaceQuat
  rw [isHomeomorph_iff_exists_inverse]
  have h1 : Continuous (quatProductEquiv D v₀) := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_evalAt_quat D v₀)
    exact continuous_id.mul (continuous_inv.comp ((continuous_singleQuatUnit D v₀).comp (continuous_evalAt_quat D v₀)))
  have h2 : Continuous (quatProductEquiv D v₀).symm :=
    (continuous_subtypeVal.comp continuous_fst).mul ((continuous_singleQuatUnit D v₀).comp continuous_snd)
  exact ⟨h1, (quatProductEquiv D v₀).symm, fun _ ↦ (quatProductEquiv D v₀).left_inv _,
    fun _ ↦ (quatProductEquiv D v₀).right_inv _, h2⟩

private lemma mem_smul_Ô_of_dvd {N M : ℕ} (hNM : M ∣ N) {x : New.𝔸f F}
    (hx : x ∈ (fun y : New.𝔸f F ↦ (N : New.𝔸f F) * y) '' (New.Ô F : Set (New.𝔸f F))) :
    x ∈ (fun y : New.𝔸f F ↦ (M : New.𝔸f F) * y) '' (New.Ô F : Set (New.𝔸f F)) := by
  obtain ⟨k, rfl⟩ := hNM
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨(k : New.𝔸f F) * y, ?_, by push_cast; ring⟩
  simpa [New.coe_algebraMap_Ô] using (New.Ô F).mul_mem (New.coe_mem_Ô (k : 𝓞 F)) hy

/-- Any open subgroup of `GL₂(𝔸_F^f)` contains `singleGL w (GL₂(𝓞_w))` for cofinitely many `w`. -/
theorem exists_finset_singleGL_le_of_isOpen (L : Subgroup (GL (Fin 2) (New.𝔸f F)))
    (hL : IsOpen (L : Set (GL (Fin 2) (New.𝔸f F)))) :
    ∃ T : Finset (New.FinPlace F), ∀ w ∉ T, ∀ k ∈ New.localIntGL (Fin 2) w,
      New.singleGL w k ∈ L := by
  classical
  have h1 : (1 : GL (Fin 2) (New.𝔸f F)) ∈ L := L.one_mem
  rw [Units.isInducing_embedProduct.isOpen_iff] at hL
  obtain ⟨U_prod, hU_open, hU_eq⟩ := hL
  have h1_prod : ((1 : Matrix (Fin 2) (Fin 2) (New.𝔸f F)),
      (1 : (Matrix (Fin 2) (Fin 2) (New.𝔸f F))ᵐᵒᵖ)) ∈ U_prod := by
    have : Units.embedProduct _ (1 : GL (Fin 2) (New.𝔸f F)) ∈ U_prod := by
      rw [← Set.mem_preimage, hU_eq]; exact h1
    simpa using this
  obtain ⟨V₁, V₂, hV₁, hV₂, hV_sub⟩ := isOpen_prod_iff.mp hU_open 1 1 h1_prod
  have hV_zero (V : Set (Matrix (Fin 2) (Fin 2) (New.𝔸f F))) (hV : V ∈ nhds (1 : Matrix _ _ _)) :
      ∃ N : ℕ, N ≠ 0 ∧ ∀ M : Matrix (Fin 2) (Fin 2) (New.𝔸f F),
        (∀ i j, ∃ y ∈ New.Ô F, M i j = (N : New.𝔸f F) * y) → 1 + M ∈ V := by
    have h0 : (fun M : Matrix (Fin 2) (Fin 2) (New.𝔸f F) ↦ 1 + M) ⁻¹' V ∈
        nhds (0 : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hV)
    have h0' : (fun M : Fin 2 → Fin 2 → New.𝔸f F ↦
          (1 : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) + Matrix.of M) ⁻¹' V ∈
        nhds (fun _ _ ↦ (0 : New.𝔸f F)) := h0
    rw [nhds_pi] at h0'
    obtain ⟨I, f, hf, hf_sub⟩ := Filter.mem_pi'.mp h0'
    have hrow (i : Fin 2) : ∃ s : Fin 2 → Set (New.𝔸f F),
        (∀ j, s j ∈ nhds (0 : New.𝔸f F)) ∧ Set.pi Set.univ s ⊆ f i := by
      have hfi := hf i
      rw [nhds_pi] at hfi
      obtain ⟨J, g, hg, hg_sub⟩ := Filter.mem_pi'.mp hfi
      exact ⟨g, hg, fun x hx ↦ hg_sub fun j _ ↦ hx j trivial⟩
    choose s hs_mem hs_sub using hrow
    have hNij (i j : Fin 2) : ∃ N : ℕ, N ≠ 0 ∧ ∀ y ∈ New.Ô F, (N : New.𝔸f F) * y ∈ s i j :=
      New.mem_nhds_zero_finAdele_iff.mp (hs_mem i j)
    choose Nij hNij_ne hNij_mem using hNij
    let N : ℕ := ∏ p : Fin 2 × Fin 2, Nij p.1 p.2
    have hN_ne : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦ hNij_ne p.1 p.2
    refine ⟨N, hN_ne, fun M hM ↦ ?_⟩
    refine hf_sub fun i _ ↦ hs_sub i fun j _ ↦ ?_
    obtain ⟨y, hy, hy_eq⟩ := hM i j
    have hdvd : Nij i j ∣ N :=
      Finset.dvd_prod_of_mem (fun p : Fin 2 × Fin 2 ↦ Nij p.1 p.2) (Finset.mem_univ (i, j))
    obtain ⟨z, hz, hz_eq⟩ := mem_smul_Ô_of_dvd hdvd ⟨y, hy, hy_eq.symm⟩
    rw [← hz_eq]
    exact hNij_mem i j z hz
  obtain ⟨N₁, hN₁, hM₁⟩ := hV_zero V₁ (hV₁.mem_nhds hV_sub.1)
  have hV₂' : IsOpen (MulOpposite.op ⁻¹' V₂) := hV₂.preimage MulOpposite.continuous_op
  obtain ⟨N₂, hN₂, hM₂⟩ := hV_zero (MulOpposite.op ⁻¹' V₂) (hV₂'.mem_nhds (by simpa using hV_sub.2.1))
  let N := N₁ * N₂
  have hNeZ : NeZero N := ⟨mul_ne_zero hN₁ hN₂⟩
  refine ⟨(New.finite_natCast_mem (K := F) N).toFinset, fun w hw k hk ↦ ?_⟩
  have hw_not : (N : 𝓞 F) ∉ w.asIdeal := by
    simpa [Set.Finite.mem_toFinset] using hw
  have hvN : Valued.v (N : New.LocField w) = 1 := by
    have h := New.v_algebraMap_eq_one hw_not
    have hcoe : ((N : 𝓞 F) : F) = (N : F) := map_natCast (algebraMap (𝓞 F) F) N
    rwa [hcoe, map_natCast] at h
  have hsingle_mem {M : Matrix (Fin 2) (Fin 2) (New.LocField w)}
      (hMint : ∀ i j, M i j ∈ New.LocInt w) (i j : Fin 2) :
      ∃ y ∈ New.Ô F, ((M - 1).map (New.singleAdele w)) i j = (N : New.𝔸f F) * y := by
    let xloc : New.LocField w := (M i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) i j) / (N : New.LocField w)
    have hxloc_mem : xloc ∈ New.LocInt w := by
      rw [New.mem_LocInt, map_div₀, hvN, div_one]
      have h1ij : (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) i j ∈ New.LocInt w := by
        rw [Matrix.one_apply]; split_ifs <;> simp
      exact (New.LocInt w).toSubring.sub_mem (hMint i j) h1ij
    let y : New.𝔸f F := New.singleAdele w xloc
    refine ⟨y, New.mem_Ô.mpr fun u ↦ ?_, ?_⟩
    · by_cases hu : u = w
      · rw [hu, ← HeightOneSpectrum.mem_adicCompletionIntegers]; simpa [y] using hxloc_mem
      · rw [← HeightOneSpectrum.mem_adicCompletionIntegers]; simp [y, New.singleAdele_of_ne hu]
    · apply FiniteAdeleRing.ext F
      intro u
      by_cases hu : u = w
      · rw [hu]
        have hNne : (N : New.LocField w) ≠ 0 := Valued.v.zero_iff.not.mp (hvN ▸ one_ne_zero)
        change New.evalAt w ((M - 1).map (New.singleAdele w) i j) = New.evalAt w ((N : New.𝔸f F) * y)
        simp only [Matrix.map_apply, Matrix.sub_apply, map_mul, map_natCast, y]
        rw [New.evalAt_apply, New.evalAt_apply, New.singleAdele_same, New.singleAdele_same]
        dsimp [xloc]
        field_simp [hNne]
      · change New.evalAt u ((M - 1).map (New.singleAdele w) i j) = New.evalAt u ((N : New.𝔸f F) * y)
        simp [y, New.singleAdele_of_ne hu]
  have hk_int := New.mem_intGL.mp hk
  have hmem₁ : (New.singleGL w k).1 ∈ V₁ := by
    change 1 + (k.1 - 1).map (New.singleAdele w) ∈ V₁
    refine hM₁ _ fun i j ↦ ?_
    obtain ⟨y, hy, hy_eq⟩ := hsingle_mem hk_int.1 i j
    obtain ⟨z, hz, hz_eq⟩ := mem_smul_Ô_of_dvd (dvd_mul_right N₁ N₂) ⟨y, hy, hy_eq.symm⟩
    exact ⟨z, hz, hz_eq.symm⟩
  have hmem₂ : MulOpposite.op (New.singleGL w k).inv ∈ V₂ := by
    have heqv : (New.singleGL w k).inv = (New.singleGL w k⁻¹).1 := rfl
    rw [heqv]
    change MulOpposite.op (1 + (k.inv - 1).map (New.singleAdele w)) ∈ V₂
    change 1 + (k.inv - 1).map (New.singleAdele w) ∈ MulOpposite.op ⁻¹' V₂
    refine hM₂ _ fun i j ↦ ?_
    obtain ⟨y, hy, hy_eq⟩ := hsingle_mem hk_int.2 i j
    obtain ⟨z, hz, hz_eq⟩ := mem_smul_Ô_of_dvd (dvd_mul_left N₂ N₁) ⟨y, hy, hy_eq.symm⟩
    exact ⟨z, hz, hz_eq.symm⟩
  have hmem : New.singleGL w k ∈ (L : Set (GL (Fin 2) (New.𝔸f F))) := by
    rw [← hU_eq]; exact hV_sub.2.2 ⟨hmem₁, hmem₂⟩
  exact hmem

/-- Every compact subgroup of `GL₂(𝔸_F^f)` has `w`-component inside `GL₂(𝓞_w)` for cofinitely many `w`. -/
theorem exists_finset_evalAt_le_localIntGL_of_isCompact (L : Subgroup (GL (Fin 2) (New.𝔸f F)))
    (hL : IsCompact (L : Set (GL (Fin 2) (New.𝔸f F)))) :
    ∃ T : Finset (New.FinPlace F), ∀ w ∉ T, ∀ g ∈ L,
      g.map (New.evalAt w) ∈ New.localIntGL (Fin 2) w := by
  classical
  let K₁ : Subgroup (GL (Fin 2) (New.𝔸f F)) := New.intGL (Fin 2) (New.Ô F)
  have hK₁_open : IsOpen (K₁ : Set (GL (Fin 2) (New.𝔸f F))) := New.isOpen_intGL New.isOpen_Ô
  let cov (g : L) : Set (GL (Fin 2) (New.𝔸f F)) := (g.1 * ·) '' (K₁ : Set (GL (Fin 2) (New.𝔸f F)))
  have hcov_open (g : L) : IsOpen (cov g) :=
    (Homeomorph.mulLeft g.1).isOpenMap _ hK₁_open
  have hcov_sub : (L : Set (GL (Fin 2) (New.𝔸f F))) ⊆ ⋃ g : L, cov g := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, 1, K₁.one_mem, by simp⟩
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover cov hcov_open hcov_sub
  have hfin_g (g : GL (Fin 2) (New.𝔸f F)) :
      {w : New.FinPlace F | g.map (New.evalAt w) ∉ New.localIntGL (Fin 2) w}.Finite := by
    have h1 : ∀ᶠ w in Filter.cofinite, ∀ i j : Fin 2, g.1 i j w ∈ w.adicCompletionIntegers F :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ (g.1 i j).2
    have h2 : ∀ᶠ w in Filter.cofinite, ∀ i j : Fin 2, g.inv i j w ∈ w.adicCompletionIntegers F :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ (g.inv i j).2
    refine (Filter.eventually_cofinite.mp (h1.and h2)).subset fun w hw ↦ ?_
    intro ⟨hw1, hw2⟩
    apply hw
    exact New.mem_intGL.mpr
      ⟨fun i j ↦ New.mem_LocInt.mpr ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp (hw1 i j)),
       fun i j ↦ New.mem_LocInt.mpr ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp (hw2 i j))⟩
  let T : Finset (New.FinPlace F) := t.biUnion fun g ↦ (hfin_g g.1).toFinset
  refine ⟨T, fun w hw x hx ↦ ?_⟩
  obtain ⟨g, hgt, k, hk, rfl⟩ := Set.mem_iUnion₂.mp (ht hx)
  have hg_mem : g.1.map (New.evalAt w) ∈ New.localIntGL (Fin 2) w := by
    by_contra hnot
    exact hw (Finset.mem_biUnion.mpr ⟨g, hgt, (hfin_g g.1).mem_toFinset.mpr hnot⟩)
  have hk_mem : k.map (New.evalAt w) ∈ New.localIntGL (Fin 2) w := New.mem_intGL_Ô.mp hk w
  simpa [map_mul] using (New.localIntGL (Fin 2) w).mul_mem hg_mem hk_mem

/-- Topological group isomorphism `GL₂(𝔸ᶠ) ≃* gl2AwaySubgroup v₀ × GL₂(F_{v₀})`. -/
def gl2ProductEquiv (v₀ : New.FinPlace F) :
    GL (Fin 2) (New.𝔸f F) ≃* gl2AwaySubgroup v₀ × GL (Fin 2) (New.LocField v₀) where
  toFun g :=
    (⟨g * (New.singleGL v₀ (g.map (New.evalAt v₀)))⁻¹, by
      change (g * (New.singleGL v₀ (g.map (New.evalAt v₀)))⁻¹).map (New.evalAt v₀) = 1
      rw [map_mul, map_inv, New.evalAt_singleGL, mul_inv_cancel]⟩,
     g.map (New.evalAt v₀))
  invFun p := p.1.1 * New.singleGL v₀ p.2
  left_inv g := inv_mul_cancel_right g _
  right_inv p := by
    have hp1 : p.1.1.map (New.evalAt v₀) = 1 := p.1.2
    refine Prod.ext (Subtype.ext ?_) ?_
    · change (p.1.1 * New.singleGL v₀ p.2) *
          (New.singleGL v₀ ((p.1.1 * New.singleGL v₀ p.2).map (New.evalAt v₀)))⁻¹ = p.1.1
      rw [map_mul, hp1, one_mul, New.evalAt_singleGL, mul_inv_cancel_right]
    · change (p.1.1 * New.singleGL v₀ p.2).map (New.evalAt v₀) = p.2
      rw [map_mul, hp1, one_mul, New.evalAt_singleGL]
  map_mul' g₁ g₂ := by
    have hcomm (u : GL (Fin 2) (New.𝔸f F)) (hu : u ∈ gl2AwaySubgroup v₀)
        (x : GL (Fin 2) (New.LocField v₀)) :
        u * New.singleGL v₀ x = New.singleGL v₀ x * u := New.GL_ext_evalAt fun w ↦ by
      by_cases hw : w = v₀
      · have hu1 : u.map (New.evalAt w) = 1 := hw ▸ hu
        rw [map_mul, map_mul, hu1, one_mul, mul_one]
      · rw [map_mul, map_mul, New.evalAt_singleGL_of_ne hw, mul_one, one_mul]
    refine Prod.ext (Subtype.ext ?_) (map_mul _ _ _)
    change g₁ * g₂ * (New.singleGL v₀ ((g₁ * g₂).map (New.evalAt v₀)))⁻¹ =
      (g₁ * (New.singleGL v₀ (g₁.map (New.evalAt v₀)))⁻¹) *
        (g₂ * (New.singleGL v₀ (g₂.map (New.evalAt v₀)))⁻¹)
    rw [map_mul, map_mul, _root_.mul_inv_rev]
    have hg₂ : g₂ * (New.singleGL v₀ (g₂.map (New.evalAt v₀)))⁻¹ ∈ gl2AwaySubgroup v₀ := by
      change (g₂ * (New.singleGL v₀ (g₂.map (New.evalAt v₀)))⁻¹).map (New.evalAt v₀) = 1
      rw [map_mul, map_inv, New.evalAt_singleGL, mul_inv_cancel]
    have hc := hcomm _ hg₂ (g₁.map (New.evalAt v₀))⁻¹
    rw [map_inv] at hc
    calc g₁ * g₂ * ((New.singleGL v₀ (g₂.map (New.evalAt v₀)))⁻¹ *
          (New.singleGL v₀ (g₁.map (New.evalAt v₀)))⁻¹)
        = g₁ * ((g₂ * (New.singleGL v₀ (g₂.map (New.evalAt v₀)))⁻¹) *
            (New.singleGL v₀ (g₁.map (New.evalAt v₀)))⁻¹) := by
          simp only [mul_assoc]
      _ = g₁ * ((New.singleGL v₀ (g₁.map (New.evalAt v₀)))⁻¹ *
            (g₂ * (New.singleGL v₀ (g₂.map (New.evalAt v₀)))⁻¹)) :=
          congrArg (g₁ * ·) hc
      _ = _ := by simp only [mul_assoc]

lemma isHomeomorph_gl2ProductEquiv (v₀ : New.FinPlace F) :
    IsHomeomorph (gl2ProductEquiv (F := F) v₀) := by
  rw [isHomeomorph_iff_exists_inverse]
  have hsingle_val : Continuous fun a : GL (Fin 2) (New.LocField v₀) ↦
      (New.singleGL (n := Fin 2) (E := F) v₀ a).1 := by
    refine continuous_matrix fun i j ↦ ?_
    have : (fun a : GL (Fin 2) (New.LocField v₀) ↦
          (New.singleGL (n := Fin 2) (E := F) v₀ a).1 i j) =
        fun a ↦ (1 : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) i j +
          New.singleAdele v₀ (a.1 i j - (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) i j) := by
      ext1 a; rfl
    rw [this]; fun_prop
  have hsingle : Continuous (New.singleGL (n := Fin 2) (E := F) v₀) :=
    Units.continuous_iff.mpr ⟨hsingle_val, hsingle_val.comp continuous_inv⟩
  have hev : Continuous (Matrix.GeneralLinearGroup.map (New.evalAt (E := F) v₀) :
      GL (Fin 2) (New.𝔸f F) → GL (Fin 2) (New.LocField v₀)) :=
    Continuous.units_map _ (continuous_matrix fun i j ↦ (New.continuous_evalAt v₀).comp
      ((continuous_apply j).comp (continuous_apply i)))
  have h1 : Continuous (gl2ProductEquiv (F := F) v₀) :=
    Continuous.prodMk (Continuous.subtype_mk
      (continuous_id.mul (continuous_inv.comp (hsingle.comp hev))) _) hev
  have h2 : Continuous (gl2ProductEquiv (F := F) v₀).symm :=
    (continuous_subtypeVal.comp continuous_fst).mul (hsingle.comp continuous_snd)
  exact ⟨h1, (gl2ProductEquiv (F := F) v₀).symm, fun _ ↦ (gl2ProductEquiv v₀).left_inv _,
    fun _ ↦ (gl2ProductEquiv v₀).right_inv _, h2⟩

/-- Glues local matrices `u w ∈ GL₂(F_w)` that lie in `GL₂(𝓞_w)` cofinitely often into `GL₂(𝔸ᶠ)`. -/
def gl2OfLocal (u : ∀ w : New.FinPlace F, GL (Fin 2) (New.LocField w))
    (hu : ∀ᶠ w in Filter.cofinite, u w ∈ New.localIntGL (Fin 2) w) :
    {U : GL (Fin 2) (New.𝔸f F) // ∀ w, U.map (New.evalAt w) = u w} :=
  let Mval : Matrix (Fin 2) (Fin 2) (New.𝔸f F) := fun i j ↦
    ⟨fun w ↦ (u w).1 i j, hu.mono fun w hw ↦
      (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mpr
        (New.mem_LocInt.mp ((New.mem_intGL.mp hw).1 i j))⟩
  let Minv : Matrix (Fin 2) (Fin 2) (New.𝔸f F) := fun i j ↦
    ⟨fun w ↦ (u w).inv i j, hu.mono fun w hw ↦
      (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mpr
        (New.mem_LocInt.mp ((New.mem_intGL.mp hw).2 i j))⟩
  let U : GL (Fin 2) (New.𝔸f F) :=
    ⟨Mval, Minv,
     New.matrix_ext_evalAt fun w ↦ by
       have h1 : Mval.map (New.evalAt w) = (u w).1 := Matrix.ext fun i j ↦ rfl
       have h2 : Minv.map (New.evalAt w) = (u w).inv := Matrix.ext fun i j ↦ rfl
       rw [Matrix.map_mul, h1, h2, (u w).val_inv]
       exact (Matrix.map_one (New.evalAt w) (map_zero _) (map_one _)).symm,
     New.matrix_ext_evalAt fun w ↦ by
       have h1 : Mval.map (New.evalAt w) = (u w).1 := Matrix.ext fun i j ↦ rfl
       have h2 : Minv.map (New.evalAt w) = (u w).inv := Matrix.ext fun i j ↦ rfl
       rw [Matrix.map_mul, h2, h1, (u w).inv_val]
       exact (Matrix.map_one (New.evalAt w) (map_zero _) (map_one _)).symm⟩
  ⟨U, fun w ↦ Units.ext <| Matrix.ext fun i j ↦ rfl⟩

end Lib.HilbertGalois.SJL