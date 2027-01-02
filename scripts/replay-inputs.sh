set -euo pipefail
cd "$(dirname "$0")/.."

awk '{ print ENVIRON["PWD"] "/" $0 }' | LC_ALL=C sort
