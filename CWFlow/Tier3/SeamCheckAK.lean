import CWFlow.Tier3.GlobalSetupAK2
import CWFlow.Tier3.ChartEnergyTransferAK
import CWFlow.Tier3.NetAdaptAK
import CWFlow.Tier3.PartitionAK2
import CWFlow.Tier3.ChartDerivAK
import CWFlow.Tier3.VelBoundAK

/-!
# Import check for the tier-3 seam

The global setup (`GlobalSetupAK2`, `ChartEnergyTransferAK`) and the chart estimates (`ChartDerivAK`,
`VelBoundAK`) can be imported together (no name clashes); P14k needs both.
-/
