import CheegerIneq.Cut
import CheegerIneq.Volume


variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable section

def conductance (s : Finset V) : NNReal := cut G s / min (volume G s) (volume G sᶜ)

def minConductance : NNReal :=
  (Finset.powerset (Finset.univ : Finset V)).inf' (Finset.powerset_nonempty Finset.univ) (conductance G)

end section
