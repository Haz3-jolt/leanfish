mkdir -p target
if [[ ! /dev/fd/9 -ef target/kani.lock ]]; then
    exec 9>>target/kani.lock
fi
flock 9
