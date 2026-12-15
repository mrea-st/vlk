// Calls into the C library whose declarations name its types, records and
// variables, some of them declared only with _GNU_SOURCE.
#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <sys/select.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

long file_size(const char *path) {
    struct stat status;
    if (stat(path, &status) != 0) {
        return -1;
    }
    return status.st_size;
}

int same_file(int fd, const char *path) {
    struct stat opened, named;
    if (fstat(fd, &opened) != 0 || stat(path, &named) != 0) {
        return 0;
    }
    return opened.st_dev == named.st_dev && opened.st_ino == named.st_ino;
}

int restart_on(int signal, void (*handler)(int)) {
    struct sigaction action = {0};
    action.sa_handler = handler;
    action.sa_flags = SA_RESTART;
    return sigaction(signal, &action, 0);
}

int wait_readable(int fd, long seconds) {
    fd_set readable;
    struct timeval timeout = {seconds, 0};
    FD_ZERO(&readable);
    FD_SET(fd, &readable);
    return select(fd + 1, &readable, 0, 0, &timeout);
}

int block_all(sigset_t *previous) {
    sigset_t all;
    sigfillset(&all);
    return pthread_sigmask(SIG_BLOCK, &all, previous);
}

int wait_signal(pthread_cond_t *condition, pthread_mutex_t *mutex) {
    pthread_condattr_t attributes;
    pthread_condattr_init(&attributes);
    pthread_cond_init(condition, &attributes);
    return pthread_cond_wait(condition, mutex);
}

int run_clean(const char *path, char *const environment[]) {
    return execle(path, path, (char *)0, environment);
}

void report(const char *message) {
    fprintf(stderr, "%s: %s\n", program_invocation_name, message);
}

int current_year(void) {
    time_t now = time(0);
    struct tm local;
    localtime_r(&now, &local);
    return local.tm_year + 1900;
}

long elapsed_microseconds(const struct timeval *start) {
    struct timeval now;
    gettimeofday(&now, 0);
    return (now.tv_sec - start->tv_sec) * 1000000 + now.tv_usec - start->tv_usec;
}

int main(int argc, char **argv) {
    struct timeval start;
    gettimeofday(&start, 0);
    report(argc > 1 ? argv[1] : "start");
    return (int)(file_size(argv[0]) + same_file(0, argv[0]) + restart_on(SIGINT, SIG_IGN)
                 + wait_readable(0, 0) + block_all(0) + current_year()
                 + elapsed_microseconds(&start));
}
